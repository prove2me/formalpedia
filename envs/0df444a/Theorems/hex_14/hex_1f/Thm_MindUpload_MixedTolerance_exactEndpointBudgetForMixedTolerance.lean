-- Prove2me | Theorems.hex_14.hex_1f.Thm_MindUpload_MixedTolerance_exactEndpointBudgetForMixedTolerance
-- name    : MindUpload.MixedTolerance.exactEndpointBudgetForMixedTolerance
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T22:48:01.714214+00:00
-- url     : https://prove2.me/theorems/141f2518-0563-50f9-bebb-0aa2f968e403
-- title:
--   Exact endpoint compatibility for two mixed absolute-relative checks
-- statement:
--   In a synthetic distributed computation, a worker's nonnegative scalar result $x$ and a second checker’s nonnegative result $y$ were each compared against a separate intermediate implementation result $z\ge0$. For a comparison with additive tolerance $e\ge0$ and relative fraction $0\le r<1$, the two readings $a,b\ge0$ are said to agree when $|a-b|\le e+r\max(a,b)$. The $x$–$z$ check used $(e_1,r_1)$ and the $z$–$y$ check used $(e_2,r_2)$. The intermediate result was not retained.
--
--   Let $c_i=1-r_i$. Prove that a nonnegative intermediate reading satisfying both checks exists if and only if
--   $$
--   c_1 c_2 y\le x+e_1+c_1 e_2
--   \qquad\text{and}\qquad
--   c_2 c_1 x\le y+e_2+c_2 e_1.
--   $$
--   The two sides are intentionally directional when the tolerance pairs differ. This criterion audits compatibility of the retained readings with the reported comparison chain. It does not identify the actual intermediate value, certify a true reference result, or assert that actual floating-point errors fit this tolerance model. The nonnegativity restriction is appropriate for a toy norm or loss statistic and is part of the problem.
-- source:
--   https://mind-upload.com/projects/distributed/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs

namespace MindUpload.MixedTolerance

def agrees (e r x y : ℝ) : Prop := |x-y| ≤ e + r * max x y

theorem exactEndpointBudgetForMixedTolerance
    (e₁ e₂ r₁ r₂ x y : ℝ) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hR₁ : r₁ < 1) (hR₂ : r₂ < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∃ z : ℝ, 0 ≤ z ∧ agrees e₁ r₁ x z ∧ agrees e₂ r₂ z y) ↔
      ((1-r₁)*(1-r₂)*y ≤ x+e₁+(1-r₁)*e₂ ∧
       (1-r₂)*(1-r₁)*x ≤ y+e₂+(1-r₂)*e₁) := by sorry

end MindUpload.MixedTolerance
