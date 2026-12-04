-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-04T07:22:40.414499+00:00
-- url     : https://prove2.me/submissions/8a90c08c-5d73-4373-9b02-0a840ebee5c4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_00.hex_01.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal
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
        (Kyprianou.Ch09.B1.expMaximum X e) n Q),
      ∃ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ),
        0 < a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
        IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
        (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
          ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) ∧
        (∀ θ : ℝ, 0 ≤ θ → (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν)) = a0 / κ θ) := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  obtain ⟨d0, νH, hd0, hsupp, hint, hrep⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal
      P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  have hbern : ∀ θ : ℝ, 0 ≤ θ →
      (fun θ : ℝ => 1 / (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν))) θ
        = 1 + d0 * θ + ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH :=
    fun θ hθ => hrep θ hθ
  have hident : ∀ θ : ℝ, 0 ≤ θ →
      (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν))
        = 1 / (1 / (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν))) :=
    fun θ _ => by rw [one_div, one_div, inv_inv]
  exact ⟨1, d0, νH,
    fun θ : ℝ => 1 / (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν)),
    one_pos, hd0, hsupp, hint, hbern, hident⟩
