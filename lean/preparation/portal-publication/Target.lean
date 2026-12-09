import Mathlib

open scoped BigOperators ComplexConjugate RealInnerProductSpace InnerProductSpace
open Set

/-- A full-correlation tensor indexed by one input for each party. -/
abbrev DesignolleBell.Tensor (N m : ℕ) := EuclideanSpace ℝ (Fin N → Fin m)

/-- The sign and reduced index in the convention `e_(j + m) = -e_j`. -/
noncomputable def DesignolleBell.normIdx (m : ℕ) (v : ℤ) : ℝ × ℕ :=
  ((-1 : ℝ) ^ (v / (m : ℤ)), (v % (m : ℤ)).toNat)

noncomputable def DesignolleBell.reduceIdx {m : ℕ} (x : Fin m) (v : ℤ) : ℝ × Fin m :=
  ((DesignolleBell.normIdx m v).1, ⟨(DesignolleBell.normIdx m v).2, by
    have hm : (0 : ℤ) < m := by exact_mod_cast Nat.zero_lt_of_lt x.isLt
    have hlo := Int.emod_nonneg v hm.ne'
    have hhi := Int.emod_lt_of_pos v hm
    dsimp [DesignolleBell.normIdx]
    exact (Int.toNat_lt_of_ne_zero (by omega)).mpr hhi⟩)

/-- The first generator exchanges the first two parties. -/
noncomputable def DesignolleBell.gen1 {N m : ℕ} (x : Fin N → Fin m) :
    ℝ × (Fin N → Fin m) :=
  (1, fun n => if h : 1 < N then x (Equiv.swap (⟨0, by omega⟩ : Fin N) ⟨1, h⟩ n) else x n)

/-- The second generator cycles the parties by one position. -/
noncomputable def DesignolleBell.gen2 {N m : ℕ} (x : Fin N → Fin m) :
    ℝ × (Fin N → Fin m) :=
  (1, fun n => x ((finRotate N).symm n))

noncomputable def DesignolleBell.shiftParty {N m : ℕ} (x : Fin N → Fin m) (n : Fin N) :
    ℝ × Fin m :=
  DesignolleBell.reduceIdx (x n) ((x n : ℤ) + if n.val = 0 then 1 else if n.val = 1 then -1 else 0)

/-- The third generator shifts the first and second inputs in opposite directions. -/
noncomputable def DesignolleBell.gen3 {N m : ℕ} (x : Fin N → Fin m) :
    ℝ × (Fin N → Fin m) :=
  (∏ n, (DesignolleBell.shiftParty x n).1, fun n => (DesignolleBell.shiftParty x n).2)

/-- The fourth generator reflects every input with the sign from the signed basis. -/
noncomputable def DesignolleBell.gen4 {N m : ℕ} (x : Fin N → Fin m) :
    ℝ × (Fin N → Fin m) :=
  (∏ n, -(DesignolleBell.reduceIdx (x n) ((m : ℤ) - (x n : ℤ))).1,
    fun n => (DesignolleBell.reduceIdx (x n) ((m : ℤ) - (x n : ℤ))).2)

noncomputable def DesignolleBell.gen {N m : ℕ} (i : Fin 4) :
    (Fin N → Fin m) → ℝ × (Fin N → Fin m) :=
  ![DesignolleBell.gen1, DesignolleBell.gen2, DesignolleBell.gen3, DesignolleBell.gen4] i

/-- Extend a signed permutation of basis tensors linearly. -/
noncomputable def DesignolleBell.act {N m : ℕ}
    (g : (Fin N → Fin m) → ℝ × (Fin N → Fin m)) (p : DesignolleBell.Tensor N m) :
    DesignolleBell.Tensor N m :=
  WithLp.toLp 2 (fun y => ∑ x, if (g x).2 = y then (g x).1 * p x else 0)

private theorem designolleBell_act_add {N m : ℕ}
    (g : (Fin N → Fin m) → ℝ × (Fin N → Fin m)) (p q : DesignolleBell.Tensor N m) :
    DesignolleBell.act g (p + q) = DesignolleBell.act g p + DesignolleBell.act g q := by
  apply PiLp.ext
  intro y
  simp only [DesignolleBell.act, PiLp.add_apply, PiLp.toLp_apply]
  simp_rw [mul_add, ite_add_zero]
  exact Finset.sum_add_distrib

private theorem designolleBell_act_smul {N m : ℕ}
    (g : (Fin N → Fin m) → ℝ × (Fin N → Fin m)) (c : ℝ) (p : DesignolleBell.Tensor N m) :
    DesignolleBell.act g (c • p) = c • DesignolleBell.act g p := by
  apply PiLp.ext
  intro y
  simp only [DesignolleBell.act, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> ring

private theorem designolleBell_act_zero {N m : ℕ}
    (g : (Fin N → Fin m) → ℝ × (Fin N → Fin m)) :
    DesignolleBell.act g (0 : DesignolleBell.Tensor N m) = 0 := by
  apply PiLp.ext
  intro y
  simp [DesignolleBell.act]

/-- The common fixed subspace of the four generators in arXiv:2310.20677v3, Eq. (23). -/
noncomputable def DesignolleBell.symSub (N m : ℕ) : Submodule ℝ (DesignolleBell.Tensor N m) where
  carrier := {p | ∀ i : Fin 4, DesignolleBell.act (DesignolleBell.gen i) p = p}
  zero_mem' := fun _ => designolleBell_act_zero _
  add_mem' := by
    intro p q hp hq i
    rw [designolleBell_act_add, hp i, hq i]
  smul_mem' := by
    intro c p hp i
    rw [designolleBell_act_smul, hp i]

/-- Orthogonal projection onto the common fixed subspace, as in Eq. (27). -/
noncomputable def DesignolleBell.Gamma (N m : ℕ) :
    DesignolleBell.Tensor N m →L[ℝ] DesignolleBell.Tensor N m :=
  (DesignolleBell.symSub N m).starProjection

/-- Full-correlation tensors of deterministic local strategies, as in Eq. (1). -/
def DesignolleBell.strategySet (N m : ℕ) : Set (DesignolleBell.Tensor N m) :=
  {v | ∃ a : Fin N → Fin m → ℝ, (∀ n x, a n x = 1 ∨ a n x = -1) ∧
    ∀ x, v x = ∏ n, a n (x n)}

def DesignolleBell.localPolytope (N m : ℕ) : Set (DesignolleBell.Tensor N m) :=
  convexHull ℝ (DesignolleBell.strategySet N m)

def DesignolleBell.crossPolytope (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  convexHull ℝ
    (Set.range (fun i : Fin k => EuclideanSpace.single i (1 : ℝ)) ∪
      Set.range (fun i : Fin k => -EuclideanSpace.single i (1 : ℝ)))

/-- The affine-equivalence conjecture in arXiv:2310.20677v3, Section V. -/
def wishpool_target_prop : Prop :=
  ∀ N m : ℕ, 3 ≤ N → 2 ≤ m →
    ∃ f : DesignolleBell.Tensor N m →ᵃ[ℝ] EuclideanSpace ℝ (Fin ((m + 1) / 2)),
      Set.InjOn f (DesignolleBell.Gamma N m '' DesignolleBell.localPolytope N m) ∧
      f '' (DesignolleBell.Gamma N m '' DesignolleBell.localPolytope N m) =
        DesignolleBell.crossPolytope ((m + 1) / 2)
