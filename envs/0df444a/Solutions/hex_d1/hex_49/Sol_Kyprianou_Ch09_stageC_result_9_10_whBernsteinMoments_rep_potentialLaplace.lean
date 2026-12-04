-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-04T07:46:23.515951+00:00
-- url     : https://prove2.me/submissions/fb227e84-78b7-4263-be7a-54595508590a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_8d.hex_46.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ν : Measure E) [IsProbabilityMeasure ν]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
      (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
      (Q : ℕ → Polynomial ℝ)
      (hX : Kyprianou.Ch09.B1.SourceModel P X F)
      (hJump : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jumpMeasure)
      (hn : 1 ≤ n) (hq : 0 < q)
      (hmoment : Kyprianou.Ch09.B1.PositiveJumpMoment jumpMeasure n)
      (hExp : Kyprianou.Ch09.B1.ExponentialHorizon ν q e)
      (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
        (Kyprianou.Ch09.B1.expMaximum X e) n Q)
      (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ)
      (ha0 : 0 < a0) (hd0 : 0 ≤ d0) (hνH0 : νH (Set.Iic 0) = 0)
      (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH)
      (hκrep : ∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH)
      (hident : ∀ θ : ℝ, 0 ≤ θ → (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν)) = a0 / κ θ),
      ∃ U : Measure ℝ, U (Set.Iio 0) = 0 ∧
        (∀ θ : ℝ, 0 < θ → (∫ x in Set.Ici (0 : ℝ), Real.exp (-θ * x) ∂U) = 1 / κ θ) ∧
        (∀ θ : ℝ, 0 < θ → (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν)) =
          a0 * ∫ x in Set.Ici (0 : ℝ), Real.exp (-θ * x) ∂U) := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
    a0 d0 νH κ ha0 hd0 hνH0 hνHint hκrep hident
  obtain ⟨U, hU0, hU⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein
      a0 d0 νH κ ha0 hd0 hνH0 hνHint hκrep
  refine ⟨U, hU0, hU, fun θ hθ => ?_⟩
  rw [hident θ (le_of_lt hθ), hU θ hθ, mul_one_div]
