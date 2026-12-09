-- Prove2me | Theorems.hex_3e.hex_93.Thm_Renaud2019_Parisian_Bridges_intervalResolventTransfer
-- name    : Renaud2019.Parisian.Bridges.intervalResolventTransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:49:33.862641+00:00
-- url     : https://prove2.me/theorems/3e93fddb-ba91-53ad-857f-b580476ee30b
-- title:
--   Chapter 8 two-sided killed resolvent on the Renaud probability space
-- statement:
--   Transfer the exact Chapter 8 interval potential through the canonical real path law, matching the scales by their Laplace transforms and transferring both exit clocks pointwise.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_5c.hex_34.Thm_Kyprianou_Ch08_StageB_source_result8_7_v2
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_14.hex_1a.Thm_LoeffenRenaud2010_Bridges_canonical_real_path_law
import Theorems.hex_3e.hex_c7.Thm_LoeffenRenaud2010_Bridges_positive_exponent_not_antitone
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section

theorem Renaud2019.Parisian.Bridges.intervalResolventTransfer {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) (a x : ℝ) (ha : 0 < a)
    (hx : 0 ≤ x) (hxa : x ≤ a) :
    ∃ U : Measure ℝ,
      IsIntervalKilledResolvent P (shifted L.X x) q a U ∧
      U = (volume.restrict (Icc 0 a)).withDensity
        (fun y : ℝ => ENNReal.ofReal (killedIntervalDensity W a x y)) := by sorry
