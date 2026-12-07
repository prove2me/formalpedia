-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.laplace_parameter_infinity_recovers_zero_mass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:30:44.167958+00:00
-- url     : https://prove2.me/submissions/a18a334f-9c9e-4026-b04b-e56af4ede271

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

private theorem kernel_limit (m : Mass) :
    Tendsto (fun θ : Time => expNegMass θ m) atTop
      (nhds (if m = 0 then (1 : Mass) else 0)) := by
  by_cases hi : m = ⊤
  · simp [hi,expNegMass]
  by_cases hz : m = 0
  · simp [hz,expNegMass]
  have hp : 0 < m.toReal := ENNReal.toReal_pos hz hi
  have hc : Tendsto (fun θ : Time => (θ : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h := Real.tendsto_exp_atBot.comp (hc.atTop_mul_const_of_neg (neg_lt_zero.mpr hp))
  have h' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  simpa [expNegMass,hi,hz,Function.comp_def, mul_neg] using h'

/-- Large Laplace parameters recover the original probability of zero
population. The explosion state contributes zero at every parameter. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (x t : Time) :
    Tendsto (laplace Y x t) atTop (nhds (Y.law x {w | Y.process t w = 0})) := by
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  let F := fun w : Ω => if Y.process t w = 0 then (1 : Mass) else 0
  have hD : Tendsto (laplace Y x t) atTop (nhds (∫⁻ w, F w ∂Y.law x)) := by
    unfold laplace
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => (1 : Mass))
    · apply Eventually.of_forall
      intro θ
      change Measurable (expNegMass θ ∘ Y.process t)
      apply Measurable.comp _ (Y.measurable_coordinate t)
      unfold expNegMass
      exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
    · apply Eventually.of_forall
      intro θ
      apply Eventually.of_forall
      intro w
      unfold expNegMass
      split
      · exact zero_le_one
      · rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg θ.coe_nonneg ENNReal.toReal_nonneg)))
    · simp
    · exact Eventually.of_forall fun w => kernel_limit (Y.process t w)
  have hm : MeasurableSet {w | Y.process t w = 0} :=
    (Y.measurable_coordinate t) (measurableSet_singleton 0)
  have hF : F = Set.indicator {w | Y.process t w = 0} (1 : Ω → Mass) := by
    funext w
    by_cases h : Y.process t w = 0 <;> simp [F,h]
  rwa [hF,lintegral_indicator_one hm] at hD
