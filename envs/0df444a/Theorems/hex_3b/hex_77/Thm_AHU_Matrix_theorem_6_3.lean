-- Prove2me | Theorems.hex_3b.hex_77.Thm_AHU_Matrix_theorem_6_3
-- name    : AHU.Matrix.theorem_6_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:28.54793+00:00
-- url     : https://prove2.me/theorems/3b778591-4f25-5050-98a7-f301ffa8cfd6
-- title:
--   Theorem 6.3 — Algorithm 6.1 computes an LUP decomposition A = LUP of every nonsingular matrix
-- statement:
--   Algorithm 6.1 calculates $L$, $U$ and $P$ such that $A=LUP$ for any nonsingular matrix $A$. For every field $K$, every $n$ a power of $2$ and every nonsingular $n\times n$ matrix $M$ over $K$ ($\det M\ne 0$): the call $\mathrm{FACTOR}(M,n,n)$ of Algorithm 6.1 can always be carried out to the end (a column with a nonzero element is always found on line 2, and $E^{-1}$ always exists on line 9), and every result $(L,U,P)$, whichever columns are chosen on line 2, has $L$ unit lower triangular, $U$ upper triangular, $P$ a permutation matrix, and $M=LUP$.
--
--   Differences from the source:
--   - reading: 'Algorithm 6.1 calculates L, U, and P such that A = LUP' → some run of FACTOR(M, n, n) exists, and every run returns L, U, P with L unit lower triangular, U upper triangular, P a permutation matrix and M = L U P; reason: line 2 leaves the column c open, so the claim is read over all runs; the proof (p. 239) shows that a nonzero column is always found and E⁻¹ always exists, which is the existence clause; the shape of L, U, P is the Output of Algorithm 6.1 (p. 235) and is proved in the same induction
--   - reading: 'for any nonsingular matrix A' → n × n matrices M over a field with n a power of 2 and det M ≠ 0; reason: the Input of Algorithm 6.1 (p. 235) is a nonsingular n × n matrix with n a power of 2; matrices have entries in a field throughout §§6.3–6.5 (p. 232)
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 6.3, p. 238

import Mathlib
import Definitions.hex_fd.hex_35.Def_AHU_Matrix_IsUpperTriangular
import Definitions.hex_f3.hex_ed.Def_AHU_Matrix_IsPermutationMatrix
import Definitions.hex_b1.hex_b6.Def_AHU_Matrix_Factor

namespace AHU.Matrix

/-- Theorem 6.3 (p. 238), Aho, Hopcroft & Ullman (1974): Algorithm 6.1 calculates `L`, `U` and
`P` such that `A = LUP` for any nonsingular matrix `A`.

For every field `K`, every `n` a power of `2` and every nonsingular `n × n` matrix `M`
(`det M ≠ 0`), the call `FACTOR(M, n, n)` of Algorithm 6.1 can always be carried out (a nonzero
column is always found on line 2 and `E⁻¹` always exists on line 9), and every result `(L, U, P)`
of it, whatever columns are chosen on line 2, has `L` unit lower triangular, `U` upper triangular,
`P` a permutation matrix and `M = LUP`. -/
theorem theorem_6_3 {K : Type*} [Field K] {n : ℕ} (hn : ∃ k : ℕ, n = 2 ^ k)
    (M : _root_.Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) :
    (∃ L U P, Factor M L U P) ∧
    ∀ L U P, Factor M L U P →
      IsUnitLowerTriangular L ∧ IsUpperTriangular U ∧ IsPermutationMatrix P ∧
        M = L * U * P := by sorry

end AHU.Matrix
