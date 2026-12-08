-- Prove2me | Theorems.hex_1a.hex_2f.Thm_LoeffenRenaud2010_Bridges_actual_avram_no_dividend_terminal_geometry
-- name    : LoeffenRenaud2010.Bridges.actual_avram_no_dividend_terminal_geometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:24:49.902765+00:00
-- url     : https://prove2.me/theorems/1a2f8eca-fbda-5554-8b0a-7afe03030fd1
-- title:
--   The original uncontrolled terminal deficit is measurable with correct boundary values
-- statement:
--   Use the stopped original reserve, zero deficit at time zero and nonpositive reserve on finite strict lower exit.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_c4.hex_41.Thm_LoeffenRenaud2010_Bridges_actual_avram_lower_exit_clock_measurable
import Theorems.hex_df.hex_01.Thm_LoeffenRenaud2010_Bridges_actual_avram_lower_exit_reserve_nonpositive
import Theorems.hex_37.hex_97.Thm_LoeffenRenaud2010_Bridges_no_dividend_ruin_is_chapter_eight_lower_clock
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_no_dividend_terminal_geometry {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x q : ℝ) (hx : 0 ≤ x) :
    LoeffenRenaud2010.admissible X x (fun _ _ => 0) ∧
    Measurable (LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0)) ∧
    (∀ w, ruinTime X x (fun _ _ => 0) w ≠ ⊤ →
       LoeffenRenaud2010.terminalSurplus X x (fun _ _ => 0) w ≤ 0) ∧
    (∀ w, ruinTime X x (fun _ _ => 0) w = 0 →
       LoeffenRenaud2010.terminalSurplus X x (fun _ _ => 0) w = 0) := by
  sorry
