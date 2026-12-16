-- Prove2me | Theorems.hex_39.hex_c8.Thm_Sublemma_MO_mo_316758
-- name    : Sublemma.MO.mo_316758
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:18:47.807988+00:00
-- url     : https://prove2.me/theorems/39c87110-f46c-5260-a545-5a0d39d85f2e
-- title:
--   Positive coefficients in a polynomial product
-- statement:
--   Let $A,B$ be real polynomials of degree at most $n$ with nonnegative coefficients. Prove that each coefficient of $AB$ is nonnegative and that the coefficient at $i$ is positive exactly when $j+k=i$ for some positive coefficients $A_j,B_k$.
-- source:
--   https://mathoverflow.net/questions/316758

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_316758 : ∀ (n : ℕ) (A B : Polynomial ℝ), A.natDegree ≤ n → B.natDegree ≤ n →
    (∀ i, 0 ≤ A.coeff i) → (∀ i, 0 ≤ B.coeff i) →
    ∀ i, 0 ≤ (A * B).coeff i ∧
      (0 < (A * B).coeff i ↔
        ∃ j k, j + k = i ∧ 0 < A.coeff j ∧ 0 < B.coeff k) := by sorry
end Sublemma.MO
