-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.levy_density_measurable_natural_past
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T00:18:41.968384+00:00
-- url     : https://prove2.me/submissions/71eda8a6-fe77-4e93-9f0d-152b73a52774

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Theorems.hex_0b.hex_6d.Thm_Kyprianou_Ch10_Bridges_clean_prepassage_past_measurable
import Theorems.hex_5a.hex_ec.Thm_Kyprianou_Ch10_Bridges_clean_state_at_observation

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x t : Time) (ht : 0 < t) :
    Measurable[levyNaturalPast X t] (levyDensity X x t) := by
  classical
  let G := {w : Ω | (∀ r : Time, r < t → 0 ≤ X.path r w) ∧ 0 ≤ X.path t w}
  let localD (w : Ω) : ℝ≥0∞ :=
    if w ∈ G then ENNReal.ofReal (X.path t w / (x : ℝ)) else 0
  have he : localD = levyDensity X x t := by
    funext w
    have H := congrArg (fun y : Time => ENNReal.ofReal ((y : ℝ) / (x : ℝ)))
      (clean_state_at_observation X hX t ht w)
    have hnn (h : (t : Mass) < Levy.firstStrictNegative X.path w) : 0 ≤ X.path t w := by
      by_contra! hneg
      exact h.not_ge (sInf_le ⟨ENNReal.coe_ne_top, by simpa using hneg⟩)
    let B : Prop := (∀ r : Time, r < t → 0 ≤ X.path r w) ∧ 0 ≤ X.path t w
    by_cases h : w ∈ G <;> by_cases h' : (t : Mass) < Levy.firstStrictNegative X.path w
    · simp only [localD,levyDensity,if_pos h,if_pos h']
    · rw [if_pos (show B from h),if_neg h',Real.coe_toNNReal _ h.2] at H
      simpa only [localD,levyDensity,if_pos h,if_neg h',NNReal.coe_zero,zero_div,ENNReal.ofReal_zero] using H
    · rw [if_neg (show ¬ B from h),if_pos h',Real.coe_toNNReal _ (hnn h')] at H
      simpa only [localD,levyDensity,if_neg h,if_pos h',NNReal.coe_zero,zero_div,ENNReal.ofReal_zero] using H
    · simp only [localD,levyDensity,if_neg h,if_neg h']
  rw [← he]
  have hcoord := (levy_real_natural_history_is_increasing X).2.2 t t le_rfl
  have hc := clean_prepassage_past_measurable X hX t
  letI : MeasurableSpace Ω := levyNaturalPast X t
  have hG : MeasurableSet G := hc.inter (measurableSet_le measurable_const hcoord)
  exact (ENNReal.measurable_ofReal.comp (hcoord.div_const _)).ite hG measurable_const
