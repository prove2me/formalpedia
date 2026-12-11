-- Prove2me | Theorems.hex_24.hex_47.Thm_Loeffen2008_Bridges_barrierVsNormalizedScale
-- name    : Loeffen2008.Bridges.barrierVsNormalizedScale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:25:48.009325+00:00
-- url     : https://prove2.me/theorems/244756a2-d637-5a64-923e-c17965208b9e
-- title:
--   Compare a barrier value against a curve normalized at the upper reserve
-- statement:
--   For the normalized scale comparator W(z)/W′(x), the barrier-value difference is nonnegative at x and no larger at any smaller reserve under the stipulated derivative bounds.
-- source:
--   Loeffen (2008), Theorem 2; https://arxiv.org/abs/0811.1862

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Bridges.barrierVsNormalizedScale (W : ℝ → ℝ) (a x : ℝ)
    (ha0 : 0 ≤ a) (hax : a < x)
    (hWzero : ∀ z < 0, W z = 0)
    (hWcont : ContinuousOn W (Ici 0)) (hWmono : MonotoneOn W (Ici 0))
    (hWdiff : DifferentiableOn ℝ W (Ioi 0))
    (hdx : 0 < deriv W x)
    (hda : 0 < a → 0 < deriv W a ∧ deriv W a ≤ deriv W x)
    (hd : ∀ z ∈ Ioo a x, deriv W z ≤ deriv W x)
    (hzero : W 0 / deriv W x ≤ divE (W 0) (scaleDeriv W a)) :
    let H : ℝ → ℝ := fun z => barrierValue W a z - W z / deriv W x
    0 ≤ H x ∧ ∀ z ≤ x, H z ≤ H x := by sorry
