-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.cadlagCylinderJumpJointMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:49:06.455912+00:00
-- url     : https://prove2.me/submissions/d5397369-7146-44f1-8f02-dfeb7ae9e5f5

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_2a.hex_1d.Thm_AvramDividend_Classical_avram_wave4_04b_joint_measurable_leftLim_of_joint_and_leftLimits
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution :
    Measurable (fun p : ℝ≥0 × {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f} =>
      p.2.1 p.1 - Function.leftLim p.2.1 p.1) := by
  let E : ℝ≥0 → {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f} → ℝ := fun t f => f.1 t
  have hs (t : ℝ≥0) : Measurable (E t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have hJ := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation
    E hs (fun f t => (f.2 t).1)
  have hzero : Measurable (fun f : {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f} => Function.leftLim f.1 (0 : ℝ≥0)) := by
    have he : (fun f : {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f} => Function.leftLim f.1 (0 : ℝ≥0)) = E 0 := by
      funext f
      exact leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun a => zero_le)
    rw [he]
    exact hs 0
  have hL := AvramDividend.Classical.avram_wave4_04b_joint_measurable_leftLim_of_joint_and_leftLimits
    E hJ hzero (fun f t _ => (f.2 t).2)
  exact hJ.sub hL
