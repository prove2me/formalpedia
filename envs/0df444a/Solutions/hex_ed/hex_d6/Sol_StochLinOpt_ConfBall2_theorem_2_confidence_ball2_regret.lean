-- Prove2me | solution 1 for StochLinOpt.ConfBall2.theorem_2_confidence_ball2_regret
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:29:35.533797+00:00
-- url     : https://prove2.me/submissions/6741684f-9c91-42bd-87d9-f428d5038bba

import Mathlib
import Theorems.hex_05.hex_53.Thm_StochLinOpt_ConfBall2_theorem_5_confidence
import Theorems.hex_8b.hex_c3.Thm_StochLinOpt_ConfBall2_theorem_6_sum_sq_regret
import Definitions.hex_f9.hex_7d.Def_StochLinOpt_ConfBall2_regret
open MeasureTheory
open Matrix
open StochLinOpt.ConfBall2

theorem solution {n : ℕ} {D : Set (Fin n → ℝ)} (hD : IsCompact D)
    (hfull : Submodule.span ℝ D = ⊤) {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {μ xstar : Fin n → ℝ}
    (hxstar : xstar ∈ D ∧ ∀ y ∈ D, μ ⬝ᵥ xstar ≤ μ ⬝ᵥ y)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℓ : ℕ → Ω → ℝ) (x : ℕ → Ω → Fin n → ℝ) (henv : IsStochLinEnv P μ D ℓ x)
    (hrun : ∀ ω, IsConfBall2Run D b δ (fun t => ℓ t ω) (fun t => x t ω)) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | ∀ T : ℕ, 2 ≤ T →
        regret μ xstar (fun t => x t ω) T ≤ Real.sqrt (8 * n * T * beta n δ T * Real.log T)} := by
  refine le_trans (theorem_5_confidence hD hfull hb hδ0 P ℓ x henv hrun) (measure_mono ?_)
  intro ω hω T hT
  have h6 := theorem_6_sum_sq_regret hD hfull hb hδ0 hδ1 henv.1 hxstar (hrun ω) T hT
    (fun t ht _ => hω t ht)
  have hcs : (regret μ xstar (fun t => x t ω) T) ^ 2 ≤
      (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, (μ ⬝ᵥ x t ω - μ ⬝ᵥ xstar) ^ 2 := by
    unfold regret
    have := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 T)
      (f := fun t => μ ⬝ᵥ x t ω - μ ⬝ᵥ xstar)
    simpa using this
  have hT0 : (0 : ℝ) ≤ T := by positivity
  have key : (regret μ xstar (fun t => x t ω) T) ^ 2 ≤ 8 * n * T * beta n δ T * Real.log T := by
    calc _ ≤ _ := hcs
      _ ≤ (T : ℝ) * (8 * n * beta n δ T * Real.log T) := mul_le_mul_of_nonneg_left h6 hT0
      _ = _ := by ring
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt key)
