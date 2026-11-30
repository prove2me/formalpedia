-- Prove2me | Theorems.hex_28.hex_ec.Thm_OAI_MetricKMedian_RationalPhysicalKernel_step_survival_s53
-- name    : OAI.MetricKMedian.RationalPhysicalKernel.step_survival_s53
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-31T06:42:45.683985+00:00
-- url     : https://prove2.me/theorems/28ec1fe2-a89e-4c04-a22e-825f114005aa
-- title:
--   OAI.MetricKMedian.RationalPhysicalKernel.step_survival_s53: intermediate lemma from OpenAI, The approximation threshold for metric k-median (result family 125)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MetricKMedian.threshold`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The approximation threshold for metric k-median (result family 125)*, OpenAI Math Release, September 24, 2026, result family 125, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MetricKMedian.RationalPhysicalKernel.step_survival` of [lean/OAI/Combinatorics/KMedian/Rounding/RationalPhysicalSurvival.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedian/Rounding/RationalPhysicalSurvival.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MetricKMedian.RationalPhysicalKernel`, with `open Finset PhysicalPotential`):
--
--   ```lean
--   theorem step_survival_s53 (d₀ : F → F → ℚ) (location : F → X)
--       (hd : ∀ i j, dist (location i) (location j)=(d₀ i j:ℝ))
--       (g β p φ P : ℚ) (hp0 : 0 ≤ p) (hφ0 : 0 ≤ φ) (hupper : (1+φ)*p ≤ 1)
--       (s : State F Δ g β) (S : Finset (CopyState.Copy (F := F) Δ))
--       {x h : ℝ} (d : F → ℝ) (hprob : (p:ℝ)=2*h*(g:ℝ))
--       (hg : 0 < (g:ℝ)) (hunit : (g:ℝ)*(Δ:ℝ)=1)
--       (hP : 0 < (P:ℝ)) (hP1 : (P:ℝ) ≤ 1/2)
--       (hh0 : 0 ≤ h) (hφ1 : (φ:ℝ) ≤ 1)
--       (hA : 1 ≤ mass (g:ℝ) s.1)
--       (hsmall : (2*h*(g:ℝ))*(2*((Δ^2:ℕ):ℝ)+8*(Δ:ℝ)) ≤ 1) (hSA : S ⊆ s.1) :
--       (step d₀ g β p φ P hp0 hφ0 hupper s).expectation
--         (fun t => mass (g:ℝ) (labels g β x (fun (_ : Unit) => d) t (fun _ => S) ())) ≤
--         (1-h/2)*mass (g:ℝ) S
--   ```
--
--   **Definitions.** The statement is written with `OAI.MetricKMedian.CopyState.Copy` (definitions bundle `OAIQ053K002` of this split); `OAI.MetricKMedian.PhysicalPotential.mass` (definitions bundle `OAIQ053K005` of this split); `OAI.MetricKMedian.RationalPhysicalKernel.Payload` and `OAI.MetricKMedian.RationalPhysicalKernel.State` (definitions bundle `OAIQ053K016` of this split); `OAI.MetricKMedian.SparseIntegerLaw.expectation` (definitions bundle `OAIQ053K037` of this split); `OAI.MetricKMedian.RationalPhysicalKernel.step` (definitions bundle `OAIQ053K039` of this split); `OAI.MetricKMedian.RationalPhysicalKernel.labels` (definitions bundle `OAIQ053K043` of this split).
--
--   **Used by.** The proof of `OAI.MetricKMedian.RationalPhysicalKernel.histories_survival_s53` of this split imports it.
-- source:
--   OpenAI, The approximation threshold for metric k-median (result family 125), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 125; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Approximation-Threshold-for-Metric-k-Median-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedian/Rounding/RationalPhysicalSurvival.lean (declaration OAI.MetricKMedian.RationalPhysicalKernel.step_survival)

import Mathlib
import Definitions.hex_58.hex_84.Def_OAIQ053K037
import Definitions.hex_93.hex_bd.Def_OAIQ053K039
import Definitions.hex_da.hex_5a.Def_OAIQ053K043

section

attribute [-instance] _root_.OAI.MetricKMedian.Complexity.FiniteComposition.Thread.alphabetFinite _root_.OAI.MetricKMedian.PCP.AlphabetReduction.paddedNodeFintype _root_.OAI.MetricKMedian.PCP.AlphabetReduction.positionFintype _root_.OAI.MetricKMedian.PCP.Compiler.adviceFintype _root_.OAI.MetricKMedian.PCP.LocalRelation.instDecidableEqEqs _root_.OAI.MetricKMedian.PCP.LocalRelation.instDecidableEqVars _root_.OAI.MetricKMedian.PCP.LocalRelation.sampleFintype _root_.OAI.MetricKMedian.PCP.Tableau.BoundedList.instFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
namespace MetricKMedian.RationalPhysicalKernel
open Finset PhysicalPotential
variable {F X : Type} [LinearOrder F] [Fintype F] [PseudoMetricSpace X] {Δ : ℕ}

attribute [local instance] OAI.MetricKMedian.RationalPhysicalKernel.instLinearOrderCopy_2
omit [Fintype F] in

theorem step_survival_s53 (d₀ : F → F → ℚ) (location : F → X)
    (hd : ∀ i j, dist (location i) (location j)=(d₀ i j:ℝ))
    (g β p φ P : ℚ) (hp0 : 0 ≤ p) (hφ0 : 0 ≤ φ) (hupper : (1+φ)*p ≤ 1)
    (s : State F Δ g β) (S : Finset (CopyState.Copy (F := F) Δ))
    {x h : ℝ} (d : F → ℝ) (hprob : (p:ℝ)=2*h*(g:ℝ))
    (hg : 0 < (g:ℝ)) (hunit : (g:ℝ)*(Δ:ℝ)=1)
    (hP : 0 < (P:ℝ)) (hP1 : (P:ℝ) ≤ 1/2)
    (hh0 : 0 ≤ h) (hφ1 : (φ:ℝ) ≤ 1)
    (hA : 1 ≤ mass (g:ℝ) s.1)
    (hsmall : (2*h*(g:ℝ))*(2*((Δ^2:ℕ):ℝ)+8*(Δ:ℝ)) ≤ 1) (hSA : S ⊆ s.1) :
    (step d₀ g β p φ P hp0 hφ0 hupper s).expectation
      (fun t => mass (g:ℝ) (labels g β x (fun (_ : Unit) => d) t (fun _ => S) ())) ≤
      (1-h/2)*mass (g:ℝ) S := by
  sorry

end MetricKMedian.RationalPhysicalKernel
end
end

end OAI
end
