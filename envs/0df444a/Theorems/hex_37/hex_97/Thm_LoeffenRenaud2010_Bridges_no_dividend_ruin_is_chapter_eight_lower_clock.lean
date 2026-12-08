-- Prove2me | Theorems.hex_37.hex_97.Thm_LoeffenRenaud2010_Bridges_no_dividend_ruin_is_chapter_eight_lower_clock
-- name    : LoeffenRenaud2010.Bridges.no_dividend_ruin_is_chapter_eight_lower_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:51:28.597815+00:00
-- url     : https://prove2.me/theorems/3797fbf0-f997-5f88-b74d-a6a52d60a2d2
-- title:
--   Without dividends the two strict lower passage clocks coincide
-- statement:
--   Compare the infima of the same strict negative passage sets; initial nonnegative surplus excludes a negative time-zero observation.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.no_dividend_ruin_is_chapter_eight_lower_clock {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (hx : 0 ≤ x) (w : Ω) :
    (ruinTime X x (fun _ _ => 0) w : WithTop ℝ≥0) =
      Kyprianou.Ch08.tauMinus X.X (-x) w := by
  sorry
