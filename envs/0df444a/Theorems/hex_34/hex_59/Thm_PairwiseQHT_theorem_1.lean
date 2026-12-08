-- Prove2me | Theorems.hex_34.hex_59.Thm_PairwiseQHT_theorem_1
-- name    : PairwiseQHT.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:13.612037+00:00
-- url     : https://prove2.me/theorems/3459eaf4-295f-58ca-a77b-f06b50f6a138
-- title:
--   Theorem 1 — pairwise reduction Err★_N ≤ Err^pg_N ≤ 4 Σ_{i<j} Err★_ij, with 4 uniformly optimal
-- statement:
--   (1) For every finite ensemble $A_1,\dots,A_N\ge0$ of positive trace-class operators on a complex Hilbert space $H$ of finite or infinite dimension,
--   $$\mathrm{Err}^\star_N\ \le\ \mathrm{Err}^{\mathrm{pg}}_N\ \le\ 4\sum_{i<j}\mathrm{Err}^\star_{ij},$$
--   where $\mathrm{Err}^\star_N=\mathrm{Err}^\star(A_1,\dots,A_N)$ is the optimal ensemble error (Eq. (2)), $\mathrm{Err}^{\mathrm{pg}}_N$ the error of the pretty good measurement (Eq. (3)) and $\mathrm{Err}^\star_{ij}=\mathrm{Err}^\star(A_i,A_j)$ the unnormalized optimal binary error (Eq. (1)).
--
--   (2) The coefficient four is uniformly optimal: for every $C<4$ there are $N$, a dimension $d$ and positive operators $A_1,\dots,A_N$ on $\mathbb C^d$ with
--   $$C\sum_{i<j}\mathrm{Err}^\star_{ij}<\mathrm{Err}^\star_N\quad\text{and}\quad C\sum_{i<j}\mathrm{Err}^\star_{ij}<\mathrm{Err}^{\mathrm{pg}}_N.$$
--
--   Differences from the source:
--   - reading: "in finite or infinite dimension" (A_i ≥ 0) → every complex Hilbert space H (no separability assumed), each A_i positive (0 ≤ A_i, Loewner order) and trace class (published IsModulusTraceClass); reason: the traces in Eqs. (2)-(3) need trace class; every trace-class operator has separable support, so allowing non-separable H changes no instance
--   - encoding: Tr of positive-operator products (real numbers) → real part of the basis-sum trace tr = basisOperatorTrace (published module QAlgorithms_Papers_Independent_Next46_P02); reason: the traces are real; same values
--   - encoding: Err★ := min over POVMs (Eq. (2)), Err★(X, Y) := min over tests 0 ≤ Π ≤ 1 (Eq. (1)) → errOpt = infimum over POVMs (Σ M_i = 1, M_i ≥ 0); errBin X Y = errOpt ![X, Y]; reason: the minimum is attained, so the value is the same; Eq. (1) is the N = 2 case of Eq. (2) with the POVM {1 − Π, Π}
--   - encoding: M_i^pg = S^{-1/2} A_i S^{-1/2}, S^{-1/2} the inverse square root on supp S → pgm A i = the bounded self-adjoint operator M vanishing on ker S with S^{1/2} M S^{1/2} = A_i (IsPGMElement); reason: S^{-1/2} is unbounded in infinite dimension while M_i^pg is bounded; the characterization determines exactly the paper's operator (in finite dimension it is the matrix S^{-1/2}A_iS^{-1/2})
--   - reading: "The coefficient four is uniformly optimal" → ∀ C < 4, ∃ N, d and positive A_1, …, A_N on ℂ^d with C Σ_{i<j} Err★_ij < Err★_N and < Err^pg_N; reason: Eq. (9), p. 3: the regular-simplex ratio (1 + √(1 − 2/N))² is < 4 for every N and tends to 4, so optimality holds only in the limit N → ∞; no fixed ensemble attains 4
-- source:
--   Kuan-Yi Lee, Ludovico Lami, Sharp pairwise reduction for quantum hypothesis testing, arXiv:2609.28440v1, Theorem 1, p. 2

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_45.hex_c6.Def_PairwiseQHT_Errors

open QAlgorithms.Papers.Independent.Next46.P02
open scoped ComplexOrder

namespace PairwiseQHT

/-- Lee–Lami, arXiv:2609.28440v1, Theorem 1 (pairwise reduction), p. 2: for every finite
ensemble `A_1, …, A_N ≥ 0` (trace class) on a complex Hilbert space of any dimension,
`Err★_N ≤ Err^pg_N ≤ 4 Σ_{i<j} Err★_ij` (4); and the coefficient four is uniformly optimal: for
every `C < 4` there is an ensemble (on some `ℂ^d`) with `C Σ_{i<j} Err★_ij < Err★_N ≤ Err^pg_N`. -/
theorem theorem_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (∀ (N : ℕ) (A : Fin N → H →L[ℂ] H), (∀ i, 0 ≤ A i) → (∀ i, IsModulusTraceClass (A i)) →
      errOpt A ≤ errPGM A ∧
      errPGM A ≤ 4 * ∑ i, ∑ j ∈ Finset.Ioi i, errBin (A i) (A j)) ∧
    (∀ C : ℝ, C < 4 → ∃ (N d : ℕ)
      (A : Fin N → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)),
      (∀ i, 0 ≤ A i) ∧
      C * ∑ i, ∑ j ∈ Finset.Ioi i, errBin (A i) (A j) < errOpt A ∧
      C * ∑ i, ∑ j ∈ Finset.Ioi i, errBin (A i) (A j) < errPGM A) := by sorry
