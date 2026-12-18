-- Prove2me | Theorems.hex_25.hex_b6.Thm_TransvCZAlmostGood_proposition_3_15
-- name    : TransvCZAlmostGood.proposition_3_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:35.166977+00:00
-- url     : https://prove2.me/theorems/25b697f2-9d09-57ff-9c63-6c0c4f20e990
-- title:
--   Proposition 3.15 — sparsity of subdivision, $S_\#$, $A_\#$ and the products (corrected: dimension bound for the subdivision clauses)
-- statement:
--   Let $\{X_n\}$ be a sparse family of finite regular cell complexes (constant $w$) and $\mathbb F_q$ a finite field of characteristic $2$.
--   1. If the dimensions of the $X_n$ are bounded by a constant $D$, then there is $w'$ such that $\{\operatorname{sd}X_n\}$ is sparse with constant $w'$, every subdivision map $S_\#$ is sparse with constant $w'$, and every approximate inverse $A_\#$ of every $X_n$ is sparse with constant $w'$ (hence so are the transposes $S^\#,A^\#$).
--   2. For fixed degrees $p,q$ there is $w'$ such that for every choice of approximate inverses and sheaves, the cup product $C^p\times C^q\to C^{p+q}$ and the cap product $C^p\times C_{p+q}\to C_q$ on every $X_n$ are sparse with constant $w'$.
--
--   Sparsity of these operators is what makes the gates of Section 5 constant-depth and the codes LDPC.
--
--   Differences from the source:
--   - correction: "Let X be a sparse cell complex. Then sd X is sparse, and S_#, S^#, A_#, A^# are sparse" (no dimension bound) → these clauses under a uniform bound D on the dimensions of the X_n; reason: counterexample (DISPROOF.md): the n-ball with the regular CW structure having two cells in each dimension below n is sparse with constant 2, but in sd X_n a vertex lies on 2n−1 edges and S_#(top cell) has 2^n terms; excluded: sparse families of unbounded dimension (all complexes of Section 5 have fixed dimension t)
--   - encoding: S^#, A^# sparse → LinSparse bounds rows and columns of S_#, A_#, which are the columns and rows of S^#, A^#; reason: the cochain maps are the transposes
--   - reading: "the cup and cap products on X are also sparse" → for fixed degrees p, q, uniformly over the family, approximate inverses and sheaves, as cell-level dependency bounds (BilinSparse); reason: the products have fixed degrees in every use; no dimension bound is needed for them
--   - generalization: finite regular cell complex (Definition 2.1) → regular cell poset `IsRegularCellPoset`: graded, even diamonds, two vertices per edge, closed cells F2-acyclic; reason: these are the properties of a regular CW face poset the paper uses (pp. 4, 12–14); every face poset of a finite regular cell complex satisfies them, so the Lean statement specializes to the source
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Proposition 3.15, p. 16

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision
import Definitions.hex_1f.hex_b6.Def_TransvCZAlmostGood_Sparse

namespace TransvCZAlmostGood

/-- Proposition 3.15 (corrected: the clauses on `sd X`, `S_#`, `A_#` assume a uniform dimension
bound): for a sparse family of regular cell complexes, if the dimensions are uniformly bounded then
`sd X` is sparse and `S_#`, `A_#` (hence their transposes `S^#`, `A^#`) are sparse; and in fixed
degrees the cup and cap products are sparse. -/
theorem proposition_3_15 {K : Type} [Field K] [Fintype K] [CharP K 2] (X : ℕ → Type)
    [∀ n, PartialOrder (X n)] [∀ n, Fintype (X n)] [∀ n, CellPoset (X n)]
    (hreg : ∀ n, IsRegularCellPoset (X n)) (w : ℕ) (hsp : SparseFamily X w) :
    (∀ D : ℕ, (∀ n (σ : X n), dim σ ≤ D) →
      ∃ w' : ℕ, SparseFamily (fun n => SD (X n)) w' ∧
        (∀ n, LinSparse (subdivMap K (X n)) w') ∧
        ∀ A : (n : ℕ) → (SD (X n) → K) →ₗ[K] (X n → K), (∀ n, IsApproxInverse (A n)) →
          ∀ n, LinSparse (A n) w') ∧
    ∀ p q : ℕ, ∃ w' : ℕ,
      ∀ A : (n : ℕ) → (SD (X n) → K) →ₗ[K] (X n → K), (∀ n, IsApproxInverse (A n)) →
        ∀ (F G : (n : ℕ) → PSheaf K (X n)) (n : ℕ),
          BilinSparse (cellCup (A n) p q (F n) (G n)) w' ∧
            BilinSparse (cellCap (A n) p q (F n) (G n)) w' := by sorry

end TransvCZAlmostGood
