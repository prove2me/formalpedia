-- Prove2me | Theorems.hex_3f.hex_4a.Thm_ChoresWMMS_poly_time_825_eps
-- name    : ChoresWMMS.poly_time_825_eps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:21:48.796554+00:00
-- url     : https://prove2.me/theorems/3f4a9cd7-f64d-5539-b88c-a0228ded2107
-- title:
--   Polynomial-time $(8.25+\epsilon)$-WMMS allocations for chores
-- statement:
--   A polynomial-time $(8.25+\epsilon)$-WMMS algorithm for chores, which strengthens the $(24+\epsilon)$ guarantee of Section 4.1.
--
--   For every constant $\epsilon>0$ there is a function $F$ on bit strings, polynomial-time computable on Cook's one-tape Turing machine, such that for every valid rational instance $I$ (positive weights, nonnegative costs), $F(\langle I\rangle)$ is the code of an allocation $A$ with
--   $$
--   v_i(A_i)\ \le\ (8.25+\epsilon)\,\mathrm{WMMS}_i\qquad\text{for every agent } i .
--   $$
--
--   The paper combines its existence of $12$-WMMS allocations with Theorem 2 to get $24+\epsilon$. Combining instead the existence of $4.125$-WMMS allocations (Nguyen–Elbassioni–Rothe, formalized as `ChoresWMMS.exists_4125_wmms`) with the same Theorem 2 gives $2\cdot4.125+\epsilon=8.25+\epsilon$.
-- source:
--   arXiv:2510.06581v2, Section 4.1 (p. 9) '(24+eps)-WMMS ... in polynomial time' with Theorem 2 (p. 8); strengthened via the 4.125 existence result of Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 4.

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

namespace ChoresWMMS

open RatInstance

theorem poly_time_825_eps (ϵ : ℝ) (hϵ : 0 < ϵ) :
    ∃ F : List Bool → List Bool, CookPvsNP.PolyTimeComputable F ∧
      ∀ I : RatInstance, I.toInstance.Valid →
        ∃ A : Fin I.m → Fin (I.nPred + 1), F I.code = allocationCode A ∧
          IsApproxWMMS I.toInstance (8.25 + ϵ) A := by sorry

end ChoresWMMS
