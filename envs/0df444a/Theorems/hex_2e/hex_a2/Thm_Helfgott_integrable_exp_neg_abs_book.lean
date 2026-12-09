-- Prove2me | Theorems.hex_2e.hex_a2.Thm_Helfgott_integrable_exp_neg_abs_book
-- name    : Helfgott.integrable_exp_neg_abs_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T11:00:15.219902+00:00
-- url     : https://prove2.me/theorems/2ea2e498-806b-5279-9b76-ee6b2f5bba5e
-- title:
--   Integrability of $e^{-c|t|}$ on the line
-- statement:
--   For $c>0$ the function $t\mapsto e^{-c|t|}$ is integrable on $\mathbb R$. The proof dominates it by $K(1+t^2)^{-1}$ with $K=\max\{1,2/c^2\}$, using $1+c^2t^2/2\le e^{c|t|}$.
-- source:
--   TernaryGoldbach.Explicit.ExplicitFormula.integrable_exp_neg_abs

import Mathlib
open Complex MeasureTheory Set Filter Real
open scoped Real

namespace Helfgott

theorem integrable_exp_neg_abs_book {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-(c * |t|))) := by sorry

end Helfgott
