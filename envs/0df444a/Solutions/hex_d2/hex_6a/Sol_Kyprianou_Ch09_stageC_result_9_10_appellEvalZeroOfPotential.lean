-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_appellEvalZeroOfPotential
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T07:07:50.410955+00:00
-- url     : https://prove2.me/submissions/bc94ac2a-00d2-4826-84d7-9da193837042
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Theorems.hex_41.hex_ca.Thm_Kyprianou_Ch09_stageC_result_9_10_appellSigns_ofPotential
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hn : 1 ≤ n)
    (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily μ Y n Q)
    (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hBern' : ∃ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ) (U : Measure ℝ),
      0 < a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) ∧
      (∀ θ : ℝ, 0 ≤ θ →
        (∫ ω, Real.exp (-θ * Y ω) ∂μ) = a0 / κ θ) ∧
      U (Set.Iio 0) = 0 ∧
      (∀ θ : ℝ, 0 < θ →
        (∫ t in Set.Ici (0 : ℝ), Real.exp (-θ * t) ∂U) = 1 / κ θ)),
    (Q n).eval 0 ≤ 0 := by
  intro Ω _ μ _ Y n Q hn hQ hY0 hBern'
  obtain ⟨a0, d0, νH, κ, U, ha0, hd0, hνH0, hνHint, hκrep, hident, hU0, hUlap⟩ := hBern'
  exact Kyprianou.Ch09.stageC_result_9_10_appellSigns_ofPotential
    μ Y n Q hn hY0 hQ
    ⟨a0, d0, νH, κ, ha0, hd0, hνH0, hνHint, hκrep, hident⟩ n hn le_rfl
