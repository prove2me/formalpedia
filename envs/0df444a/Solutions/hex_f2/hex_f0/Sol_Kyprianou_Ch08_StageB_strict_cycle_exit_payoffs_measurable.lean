-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strict_cycle_exit_payoffs_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:14:44.013926+00:00
-- url     : https://prove2.me/submissions/e0977629-c138-4b6c-81ef-22e48b72bfca

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (q θ r b : ℝ) (hm : ∀ t, Measurable (X t))
    (hr : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    Measurable (strictUpperCycleDiscount X q r b) ∧
      Measurable (strictDownTiltedCyclePayoff X q θ r b) := by
  let Y := shifted X r
  let L : Ω → ℝ≥0∞ := fun w => tauMinus Y 0 w
  let U : Ω → ℝ≥0∞ := fun w => tauPlus Y b w
  have hYm (t : ℝ≥0) : Measurable (Y t) := measurable_const.add (hm t)
  have hYr (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => Y s w) (Ici t) t :=
    continuousWithinAt_const.add (hr w t)
  have hLm : Measurable L := (strict_passage_extended_clocks_measurable Y 0 hYm hYr).2
  have hUm : Measurable U := (strict_passage_extended_clocks_measurable Y b hYm hYr).1
  have hYjoint := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation Y hYm hYr
  have hLf : Measurable (fun w => (L w).toNNReal) := ENNReal.measurable_toNNReal.comp hLm
  have hUf : Measurable (fun w => (U w).toNNReal) := ENNReal.measurable_toNNReal.comp hUm
  have hYexit := hYjoint.comp (hLf.prodMk measurable_id)
  have hUeq : strictUpperCycleDiscount X q r b = fun w =>
      if U w < L w then Real.exp (-q * (U w).toNNReal) else 0 := by
    funext w
    unfold strictUpperCycleDiscount
    change (if U w < L w then discountedAt q (U w) else 0) = _
    by_cases hw : U w < L w
    · have hfin : U w ≠ ⊤ := (hw.trans_le le_top).ne
      have heq : (↑(U w).toNNReal : ℝ≥0∞) = U w := ENNReal.coe_toNNReal hfin
      rw [if_pos hw, if_pos hw, ← heq]
      simp [discountedAt]
    · simp [hw]
  have hLeq : strictDownTiltedCyclePayoff X q θ r b = fun w =>
      if L w < U w then Real.exp (-q * (L w).toNNReal + θ * Y (L w).toNNReal w) else 0 := by
    funext w
    unfold strictDownTiltedCyclePayoff
    change (if L w < U w then (match (L w : WithTop ℝ≥0) with
      | ⊤ => 0
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ) + θ * Y t w)) else 0) = _
    by_cases hw : L w < U w
    · have hfin : L w ≠ ⊤ := (hw.trans_le le_top).ne
      have heq : (↑(L w).toNNReal : ℝ≥0∞) = L w := ENNReal.coe_toNNReal hfin
      rw [if_pos hw, if_pos hw, ← heq]
      simp
    · simp [hw]
  rw [hUeq,hLeq]
  exact ⟨Measurable.ite (measurableSet_lt hUm hLm)
       (Real.measurable_exp.comp (measurable_const.mul (measurable_coe_nnreal_real.comp hUf)))
       measurable_const,
    Measurable.ite (measurableSet_lt hLm hUm) (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_coe_nnreal_real.comp hLf)).add
        (measurable_const.mul hYexit))) measurable_const⟩
