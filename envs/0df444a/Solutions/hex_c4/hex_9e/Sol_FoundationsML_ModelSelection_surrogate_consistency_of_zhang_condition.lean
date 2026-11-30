-- Prove2me | solution 1 for FoundationsML.ModelSelection.surrogate_consistency_of_zhang_condition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:05.104994+00:00
-- url     : https://prove2.me/submissions/3896cebd-0a85-4789-a383-991085db6cab

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_8c.hex_b9.Thm_FoundationsML_ModelSelection_convex_surrogate_bound_v2
import Theorems.hex_65.hex_e6.Thm_FoundationsML_ModelSelection_bayes_score_optimal

open MeasureTheory Filter Topology FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (Φ : ℝ → ℝ)
    (hΦconv : ConvexOn ℝ Set.univ Φ) (hΦmono : Monotone Φ)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η Φ x (hΦstar x)) DX)
    (s c : ℝ) (hs : 1 ≤ s) (hc : 0 < c)
    (hbound : ∀ x, |BayesScore η x| ^ s ≤
      c ^ s * (PhiLossPointwise η Φ x 0 - PhiLossPointwise η Φ x (hΦstar x)))
    (h : ℕ → X → ℝ) (hh_meas : ∀ n, Measurable (h n))
    (hh_int : ∀ n, Integrable (fun x => PhiLossPointwise η Φ x (h n x)) DX)
    (hconv : Tendsto (fun n => ExpectedPhiLoss DX η Φ (h n)) atTop
      (𝓝 (ExpectedPhiLoss DX η Φ hΦstar))) :
    Tendsto (fun n => ScoringRisk DX η (h n)) atTop (𝓝 (ScoringRisk DX η (BayesScore η))) := by
  set Rs := ScoringRisk DX η (BayesScore η)
  set Ls := ExpectedPhiLoss DX η Φ hΦstar
  have hup : ∀ n, ScoringRisk DX η (h n) ≤ Rs + 2 * c * (ExpectedPhiLoss DX η Φ (h n) - Ls) ^ (1 / s) := by
    intro n
    have := convex_surrogate_bound_v2 DX η hη_meas hη Φ hΦconv hΦmono hΦstar hΦstar_meas hΦstar_min
      hΦstar_int s c hs hc hbound (h n) (hh_meas n) (hh_int n)
    linarith
  have hlow : ∀ n, Rs ≤ ScoringRisk DX η (h n) := fun n =>
    (bayes_score_optimal DX η hη_meas hη).2 (h n) (hh_meas n)
  have hs0 : 0 < 1 / s := by positivity
  have hlim : Tendsto (fun n => Rs + 2 * c * (ExpectedPhiLoss DX η Φ (h n) - Ls) ^ (1 / s)) atTop
      (𝓝 Rs) := by
    have h1 : Tendsto (fun n => ExpectedPhiLoss DX η Φ (h n) - Ls) atTop (𝓝 0) := by
      have := hconv.sub_const Ls
      simpa using this
    have h2 : Tendsto (fun n => (ExpectedPhiLoss DX η Φ (h n) - Ls) ^ (1 / s)) atTop (𝓝 0) := by
      have hc0 := Real.continuousAt_rpow_const 0 (1 / s) (Or.inr hs0.le)
      have := hc0.tendsto.comp h1
      rw [Real.zero_rpow hs0.ne'] at this
      exact this
    have := (h2.const_mul (2 * c)).const_add Rs
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlow hup
