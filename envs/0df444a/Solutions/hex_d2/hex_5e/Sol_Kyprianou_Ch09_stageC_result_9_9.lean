-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T01:22:35.97722+00:00
-- url     : https://prove2.me/submissions/49a86f39-ea53-41c3-ac8e-f38823fdd8f5

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_07.hex_1c.Thm_Kyprianou_Ch09_AppellLane_appellShiftedMeanValueAE
import Theorems.hex_88.hex_0a.Thm_Kyprianou_Ch09_stageC_result_9_10_appell_integrable_moments
import Theorems.hex_c8.hex_f5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
import Theorems.hex_ba.hex_1c.Thm_Kyprianou_Ch09_AppellLane_weakPassageExponentialSupRestart

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Kyprianou.Ch09
open scoped NNReal ENNReal

theorem solution :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ)
    (hX : B1.SourceModel P X F)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e)
    (hQ : B1.AppellPolynomialFamily (P.prod ν)
      (B1.expMaximum X e) n Q),
    ∀ a x : ℝ, 0 < a →
      (∫ ω, match B1.firstWeakAbove
        (fun t ξ => x + X t ξ) a ω with
        | ⊤ => (0 : ℝ)
        | (t : ℝ≥0) =>
          Real.exp (-q * (t : ℝ)) * (x + X t ω) ^ n ∂P) =
      B1.appellCandidateValue P ν X e (Q n) a x := by
  intro Ω E mΩ mE P iP ν iν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ a x ha
  let μ := P.prod ν
  let Y := Kyprianou.Ch09.B1.expMaximum X e
  have hY : AEMeasurable Y μ := by
    simpa using
      (Kyprianou.Ch09.stageC_result_9_10_appell_integrable_moments μ Y n Q hQ 1 hn).aemeasurable
  have hY0 := (stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
    P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ).2.1
  let hRestart := Kyprianou.Ch09.AppellLane.weakPassageExponentialSupRestart
    P ν F X e q hX hq hExp hY a x
  let hmean := Kyprianou.Ch09.AppellLane.appellShiftedMeanValueAE μ Y n Q hn hY0 hQ
  have htrunc : Integrable (fun p => if a ≤ x + Y p then (Q n).eval (x + Y p) else 0) μ := by
    let g := fun y : ℝ => if a ≤ x + y then (Q n).eval (x + y) else 0
    have hg : Measurable g := Measurable.ite (measurableSet_le measurable_const
      (measurable_const.add measurable_id))
      ((Q n).continuous.measurable.comp (measurable_const.add measurable_id)) measurable_const
    apply (hmean x).1.mono (hg.comp_aemeasurable hY).aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      change ‖g (Y p)‖ ≤ ‖(Q n).eval (x + Y p)‖
      by_cases hp : a ≤ x + Y p <;> simp [g, hp]
  have h := hRestart ((Q n).eval) (Q n).continuous.measurable htrunc
  change _ = Kyprianou.Ch09.B1.appellCandidateValue P ν X e (Q n) a x at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by
    dsimp only
    generalize B1.firstWeakAbove (fun t ξ => x + X t ξ) a w = u
    induction u using WithTop.recTopCoe with
    | top => rfl
    | coe t =>
      change Real.exp (-q * (t : ℝ)) * (x + X t w) ^ n =
        Real.exp (-q * (t : ℝ)) *
          (∫ p, (Q n).eval (x + X t w + Y p) ∂μ)
      rw [(hmean (x + X t w)).2]
