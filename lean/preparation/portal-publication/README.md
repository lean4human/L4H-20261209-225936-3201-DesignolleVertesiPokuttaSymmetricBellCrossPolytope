# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Designolle–Vértesi–Pokutta conjecture on symmetric Bell cross-polytopes

## Original statement

    Let $N\ge 3$ be the number of parties and $m\ge 2$ the number of inputs available to each party. Write $L_N^{(m)}$ for the local polytope of full correlations and $\Gamma$ for its symmetrising projection defined below.
    
    Is it true for every such $N$ and $m$ that $\Gamma(L_N^{(m)})$ is affinely equivalent to the $\lceil m/2\rceil$-dimensional cross-polytope?

## Source or original work

    Sébastien Designolle, Tamás Vértesi, and Sebastian Pokutta, Symmetric multipartite Bell inequalities via Frank-Wolfe algorithms, arXiv:2310.20677v3 (5 October 2026). Journal version in Phys. Rev. A 109, 022205 (2024), DOI 10.1103/PhysRevA.109.022205. Section V, “Symmetrised local polytopes,” p. 4 (PDF page 4), first paragraph after the heading. The authors conjecture that the symmetric polytope is “affinely equivalent to the cross-polytope in dimension ⌈m/2⌉” in general.

## Definitions and assumptions

    Index the parties by $1,\ldots,N$ and the inputs by $0,\ldots,m-1$. The polytope $L_N^{(m)}$ is the convex hull of the tensors
    $$
    d_{x_1,\ldots,x_N}=\prod_{n=1}^N a_n(x_n),\qquad a_n:\{0,\ldots,m-1\}\to\{-1,1\}.
    $$
    
    On basis tensors $e_{x_1}\otimes\cdots\otimes e_{x_N}$, the four generators act by swapping the first two factors, cycling all factors one place to the right, shifting the first input by $+1$ and the second by $-1$, and replacing every $e_x$ by $-e_{m-x}$, respectively. The signed wrap convention is $e_{j+m}=-e_j$ for integer $j$. The map $\Gamma$ is the orthogonal projection onto the common fixed subspace of these generators, equivalently the Reynolds average over the group they generate.
    
    For $k=\lceil m/2\rceil$, the standard cross-polytope is the convex hull of $\{\pm e_i:1\le i\le k\}$ in $\mathbb R^k$. Affine equivalence here means that an affine map from the full tensor space to $\mathbb R^k$ restricts to a bijection between $\Gamma(L_N^{(m)})$ and this cross-polytope.
