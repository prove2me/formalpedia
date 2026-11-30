-- Prove2me | Theorems.hex_34.hex_8d.Thm_OAI_SKValue_IsDiffusion_gradientMoment_continuous
-- name    : OAI.SKValue.IsDiffusion.gradientMoment_continuous
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-26T07:48:15.238301+00:00
-- url     : https://prove2.me/theorems/348d762e-bf2e-4a2c-a4ef-c2146f553e26
-- title:
--   OAI.SKValue.IsDiffusion.gradientMoment_continuous: intermediate lemma from OpenAI, QAOA attains the SK ground-state energy in the thermodynamic-first limit
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.SKValue.value_consequences`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *QAOA attains the SK ground-state energy in the thermodynamic-first limit*, OpenAI Math Release, September 25, 2026, result family 281, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SKValue.IsDiffusion.gradientMoment_continuous` of [lean/OAI/Probability/SKValue/SKValue/Variation/OrderVariations.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Probability/SKValue/SKValue/Variation/OrderVariations.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SKValue`, with `open MeasureTheory ProbabilityTheory Set Filter`, `open scoped Topology NNReal ENNReal BigOperators`):
--
--   ```lean
--   lemma IsDiffusion.gradientMoment_continuous {W : BrownianSpace} {γ : OrderParameter}
--       {X : ℝ → W.Ω → ℝ} (hX : IsDiffusion W γ X) :
--       ContinuousOn (gradientMoment W γ X) (Ico (0 : ℝ) 1)
--   ```
--
--   **Definitions.** The statement is written with `OAI.SKValue.gradientMoment` (definitions bundle `OAIQ4Sk000` of this split); `OAI.SKValue.BrownianSpace`, `OAI.SKValue.IsDiffusion` and `OAI.SKValue.OrderParameter` (the published bundle `Def_SKValue`).
--
--   **Used by.** The proofs of `OAI.SKValue.IsDiffusion.contactPotential_hasDerivAt`, `OAI.SKValue.IsDiffusion.moment_convexOn_zero_closed`, `OAI.SKValue.IsDiffusion.moment_difference_integrable`, `OAI.SKValue.IsMinimizer.coeff_constant_of_contactPositive`, `OAI.SKValue.IsMinimizer.contactPotential_nonneg`, `OAI.SKValue.IsMinimizer.contact_origin_of_positive` and `OAI.SKValue.IsMinimizer.gradient_moment_contact` of this split import it.
-- source:
--   OpenAI, QAOA attains the SK ground-state energy in the thermodynamic-first limit, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 281; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/QAOA-attains-the-SK-ground-state-energy-in-the-thermodynamic-first-limit-September-25-2026/QAOA-attains-the-SK-ground-state-energy-in-the-thermodynamic-first-limit-September-25-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Probability/SKValue/SKValue/Variation/OrderVariations.lean (declaration OAI.SKValue.IsDiffusion.gradientMoment_continuous)

import Mathlib
import Definitions.hex_08.hex_d1.Def_SKValue
import Definitions.hex_52.hex_d2.Def_OAIQ4Sk000

section

attribute [-instance] _root_.OAI.SKValueG.expOneNoAtoms _root_.OAI.SKValueG.expOneProbability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
namespace SKValue

lemma IsDiffusion.gradientMoment_continuous {W : BrownianSpace} {γ : OrderParameter}
    {X : ℝ → W.Ω → ℝ} (hX : IsDiffusion W γ X) :
    ContinuousOn (gradientMoment W γ X) (Ico (0 : ℝ) 1) := by
  sorry

end SKValue

end

end OAI
end
