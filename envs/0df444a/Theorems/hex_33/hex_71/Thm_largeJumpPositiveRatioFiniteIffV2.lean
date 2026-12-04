-- Prove2me | Theorems.hex_33.hex_71.Thm_largeJumpPositiveRatioFiniteIffV2
-- name    : largeJumpPositiveRatioFiniteIffV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:58:10.263875+00:00
-- url     : https://prove2.me/theorems/33716b1b-2e97-5b72-8754-f71ceebfd710
-- title:
--   The normalized large-jump IID positive ratio test and the Lévy test have the same finiteness
-- statement:
--   For a finite large-jump restriction with positive negative tail beyond minus two, the Erickson positive-mark ratio of its normalized probability law is finite exactly when the corrected Lévy-measure test for negative drift is finite.
-- source:
--   Kyprianou (2006), Theorem 7.2; Sato (2001), Theorem 5.8; Erickson (1973)

import Theorems.hex_4c.hex_c8.Thm_Kyprianou_Ch07_Bridges_ratioIntegralFiniteUnderBoundedAdditiveDenominator
import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Definitions.hex_0e.hex_b8.Def_Kyprianou_Ch07_LevyTailTestsV2
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false

theorem largeJumpPositiveRatioFiniteIffV2
    (Pi : Measure Real)
    (hM : Pi {z : Real | 1 ≤ |z|} < ⊤)
    (hneg : 0 < Pi (Iio (-2:Real))) :
    let M := Pi.restrict {z : Real | 1 ≤ |z|}
    let F := (M univ)⁻¹ • M
    iidPositiveRatioTest F < ⊤ ↔ negativeDriftTailTestV2 Pi < ⊤ := by
  sorry
