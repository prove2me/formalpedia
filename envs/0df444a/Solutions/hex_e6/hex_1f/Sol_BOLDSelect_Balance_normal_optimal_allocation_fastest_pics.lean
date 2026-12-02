-- Prove2me | solution 1 for BOLDSelect.Balance.normal_optimal_allocation_fastest_pics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:51:08.514861+00:00
-- url     : https://prove2.me/submissions/7f5c015d-ff55-41e4-92b8-1f6b80e0fc85

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_89.hex_ec.Thm_BOLDSelect_Balance_normal_pics_rate_of_tendsto
import Theorems.hex_e7.hex_d8.Thm_BOLDSelect_Balance_normal_balance_conditions_optimal

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar) (hne : ∃ x, x ≠ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (h7 : α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ))
    (h8 : ∀ x y, x ≠ xstar → y ≠ xstar →
      (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
      (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y))
    (β : Fin M → ℝ) (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1)
    (N N' : Fin M → ℕ → ℕ)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (α x)))
    (hN' : ∀ x, Tendsto (fun n : ℕ => (N' x n : ℝ) / n) atTop (𝓝 (β x))) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n <
          (∑ k ∈ Finset.range (N x n), W x k ω) / N x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar}, (μ xstar - μ x) ^ 2 /
        (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x)))) ∧
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N' xstar n), W xstar k ω) / N' xstar n <
          (∑ k ∈ Finset.range (N' x n), W x k ω) / N' x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar}, (μ xstar - μ x) ^ 2 /
        (2 * ((s xstar : ℝ) / β xstar + (s x : ℝ) / β x)))) ∧
    (⨅ x : {x : Fin M // x ≠ xstar}, (μ xstar - μ x) ^ 2 /
        (2 * ((s xstar : ℝ) / β xstar + (s x : ℝ) / β x))) ≤
      ⨅ x : {x : Fin M // x ≠ xstar}, (μ xstar - μ x) ^ 2 /
        (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x)) := by
  refine ⟨normal_pics_rate_of_tendsto P Fam s hs hFam μ xstar hxstar hne W hW N α hα hN,
    normal_pics_rate_of_tendsto P Fam s hs hFam μ xstar hxstar hne W hW N' β hβ hN', ?_⟩
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty {x : Fin M // x ≠ xstar} := ⟨⟨x0, hx0⟩⟩
  refine le_ciInf fun x => ?_
  obtain ⟨y, hy, hle⟩ := normal_balance_conditions_optimal μ (fun z => (s z : ℝ)) α xstar
    (fun z => by have := hs z; positivity) hxstar hα hα1 h7 h8 β hβ hβ1 x.1 x.2
  refine (ciInf_le (Finite.bddBelow_range _) ⟨y, hy⟩).trans ?_
  have e1 : (μ xstar - μ y) ^ 2 = (μ y - μ xstar) ^ 2 := by ring
  have e2 : (μ xstar - μ x.1) ^ 2 = (μ x.1 - μ xstar) ^ 2 := by ring
  simp only [e1, e2]
  exact hle


