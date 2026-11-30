-- Prove2me | Theorems.hex_13.hex_8f.Thm_OAI_Rokhlin_tail_finite_correlation_zero
-- name    : OAI.Rokhlin.tail_finite_correlation_zero
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-26T06:46:39.239744+00:00
-- url     : https://prove2.me/theorems/138f6967-8399-4c65-bc36-d951d5036197
-- title:
--   OAI.Rokhlin.tail_finite_correlation_zero: intermediate lemma from OpenAI, Rokhlin's multiple-mixing problem for one transformation
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Rokhlin.mixing_all_finite_orders`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Rokhlin's multiple-mixing problem for one transformation*, OpenAI Math Release, September 23, 2026, result family 145, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Rokhlin.tail_finite_correlation_zero` of [lean/OAI/Dynamics/MultipleMixing/MultipleMixing/Tail.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Dynamics/MultipleMixing/MultipleMixing/Tail.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Rokhlin`, with `open MeasureTheory Filter`, `open scoped Topology BigOperators`):
--
--   ```lean
--   theorem tail_finite_correlation_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
--       (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
--       (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
--         Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
--       (hk : 3 ≤ Fintype.card I) (d : ℕ → I → ℕ)
--       (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set Ω,
--         (∀ j, MeasurableSet (s j)) → Tendsto
--           (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop
--           (𝓝 (∏ j : J, μ (s j))))
--       (a : Ω → A) (ha : Measurable a) (b : Ω → B)
--       (hb : Measurable[observableTail μ T a] b) (v : B → ℝ)
--       (hc : ∫ x, v (b x) ∂μ = 0) (hv : ∀ z, |v z| ≤ 1)
--       (i : I) (f : I → A → ℝ) (hf : ∀ j z, |f j z| ≤ 1) :
--       Tendsto (fun r => ∫ x, ∏ j, if j=i then v (b ((T^[d r j]) x))
--         else f j (a ((T^[d r j]) x)) ∂μ) atTop (𝓝 0)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Rokhlin.observableTail` (definitions bundle `OAIQ3Ro001` of this split).
--
--   **Used by.** The proof of `OAI.Rokhlin.tail_correlation_zero` of this split imports it.
-- source:
--   OpenAI, Rokhlin's multiple-mixing problem for one transformation, OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 145; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Dynamics/MultipleMixing/MultipleMixing/Tail.lean (declaration OAI.Rokhlin.tail_finite_correlation_zero)

import Mathlib
import Definitions.hex_6f.hex_b2.Def_OAIQ3Ro001

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace Rokhlin

section
open MeasureTheory Filter
open scoped Topology BigOperators
variable {Ω : Type*} {I A B : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [TopologicalSpace B] [DiscreteTopology B] [BorelSpace B]

theorem tail_finite_correlation_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
    (hk : 3 ≤ Fintype.card I) (d : ℕ → I → ℕ)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set Ω,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, μ (s j))))
    (a : Ω → A) (ha : Measurable a) (b : Ω → B)
    (hb : Measurable[observableTail μ T a] b) (v : B → ℝ)
    (hc : ∫ x, v (b x) ∂μ = 0) (hv : ∀ z, |v z| ≤ 1)
    (i : I) (f : I → A → ℝ) (hf : ∀ j z, |f j z| ≤ 1) :
    Tendsto (fun r => ∫ x, ∏ j, if j=i then v (b ((T^[d r j]) x))
      else f j (a ((T^[d r j]) x)) ∂μ) atTop (𝓝 0) := by
  sorry
end

open MeasureTheory Filter
open scoped Topology BigOperators

end Rokhlin

end

end OAI
end
