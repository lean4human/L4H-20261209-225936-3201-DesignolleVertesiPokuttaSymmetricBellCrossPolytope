-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Quantum.Entanglement.SymmetricBellPolytopeNotCrossPolytope

open Set

open D5.S3.Quantum.Entanglement.SymmetricBellPolytopeNotCrossPolytope in
private theorem designolleBell_crossPolytope_eq (k : ℕ) :
    crossPolytope k = DesignolleBell.crossPolytope k := by
  unfold crossPolytope D5.S3.Combinatorics.Geometry.CrossPolytopeFaceCounts.crossHull
    DesignolleBell.crossPolytope
  change ((EuclideanSpace.equiv (Fin k) ℝ).symm.toLinearMap :
    (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_setOf_eq, Finset.mem_univ, true_and,
    Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨y, ⟨i, rfl | rfl⟩, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, by simp only [map_neg]; rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Pi.single i 1, ⟨i, Or.inl rfl⟩, rfl⟩
    · exact ⟨-Pi.single i 1, ⟨i, Or.inr rfl⟩, by simp only [map_neg]; rfl⟩

open D5.S3.Quantum.Entanglement.SymmetricBellPolytopeNotCrossPolytope in
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply result
  intro N m hN hm
  obtain ⟨f, hInjective, hImage⟩ := h N m hN hm
  exact ⟨f, hInjective, hImage.trans (designolleBell_crossPolytope_eq _).symm⟩
