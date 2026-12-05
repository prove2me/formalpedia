-- Prove2me | Theorems.hex_3f.hex_75.Thm_Kyprianou_Ch08_StageB_impulseOccupationSplitAvram
-- name    : Kyprianou.Ch08.StageB.impulseOccupationSplitAvram
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:58:34.400299+00:00
-- url     : https://prove2.me/theorems/3f7588d1-0fe7-55e7-8a92-36377453d606
-- title:
--   Actual reserve occupation across the first impulse payment
-- statement:
--   The delayed dividend reserve occupation equals its ordinary interval occupation plus the first successful discount times the fresh reset occupation on the shifted path.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_95.hex_0f.Thm_Kyprianou_Ch08_StageB_impulse_first_upper_clock_restart
import Theorems.hex_26.hex_d5.Thm_Kyprianou_Ch08_StageB_strict_ruin_clock_truncated_agrees_before_horizon
import Theorems.hex_8f.hex_af.Thm_Kyprianou_Ch08_StageB_sup_impulse_reserve_in_stage
import Theorems.hex_5c.hex_78.Thm_Kyprianou_Ch08_StageB_source_cycle_clocks_agree_avram
import Theorems.hex_93.hex_61.Thm_Kyprianou_Ch08_StageB_killedOccupationAtFirstReset
import Theorems.hex_4c.hex_2f.Thm_Kyprianou_Ch08_StageB_impulseReserveAndRuinJoint
import Theorems.hex_01.hex_44.Thm_AvramDividend_Classical_firstUpcrossing_value_eq_threshold
import Theorems.hex_f0.hex_a7.Thm_AvramDividend_Classical_firstUpcrossing_finite_attained_times_strict
import Theorems.hex_a9.hex_c8.Thm_AvramDividend_Classical_chat03_official_strict_passage_no_finite_ties
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.impulseOccupationSplitAvram {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (A : SpectrallyNegativeLevy P F)
    (hXm : ∀ t, Measurable (A.X t))
    (q x a d c : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) (ha : 0 < a) (hd : 0 < d)
    (w : Ω) (hB : ∀ t : ℝ≥0, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = A.X s w}) :
    let X := A.X
    let U := tauPlus (shifted X (a-x)) (a+d) w
    let L := tauMinus (shifted X (a-x)) 0 w
    let r := U.untopD (0 : ℝ≥0)
    let Y := fun s (_ : Unit) => X (r+s) w - X r w
    let K (C : ℝ≥0∞) (R : ℝ≥0 → ℝ) := ∫⁻ t : ℝ≥0,
      if (t : ℝ≥0∞) < C ∧ c ≤ R t then ENNReal.ofReal (Real.exp (-q * (t : ℝ))) else 0
      ∂positiveTimeLebesgue
    K (supImpulseRuin X x a d w) (fun t => supImpulseReserve X x a d t w) =
      K (min L U) (fun t => shifted X (a-x) t w) +
        ENNReal.ofReal (strictUpperCycleDiscount X q (a-x) (a+d) w) *
          K (supImpulseRuin Y 0 a d ()) (fun s => supImpulseReserve Y 0 a d s ()) := by sorry
