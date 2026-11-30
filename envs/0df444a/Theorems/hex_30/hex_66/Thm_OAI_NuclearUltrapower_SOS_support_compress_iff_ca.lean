-- Prove2me | Theorems.hex_30.hex_66.Thm_OAI_NuclearUltrapower_SOS_support_compress_iff_ca
-- name    : OAI.NuclearUltrapower.SOS.support_compress_iff_ca
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T18:20:48.045867+00:00
-- url     : https://prove2.me/theorems/30662557-e578-4011-803d-a96016a23654
-- title:
--   OAI.NuclearUltrapower.SOS.support_compress_iff_ca: intermediate lemma from OpenAI, A counterexample to the coarse Novikov conjecture (result family 307)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.CoarseAssembly.bounded_geometry_graph_counterexample_unconditional`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A counterexample to the coarse Novikov conjecture (result family 307)*, OpenAI Math Release, September 23, 2026, result family 307, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0), ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NuclearUltrapower.SOS`):
--
--   ```lean
--   theorem support_compress_iff_ca (ps : Poly α) (g : α) :
--       g ∈ (compress ps).map Prod.fst ↔ g ∈ ps.map Prod.fst
--   ```
--
--   **Definitions.** The statement is written with `OAI.NuclearUltrapower.SOS.Poly` (definitions bundle `OAIQ229C003` of this split); `OAI.NuclearUltrapower.SOS.compress` (definitions bundle `OAIQ229C015` of this split).
--
--   **Used by.** The proofs of `OAI_CoarseAssembly_provedKazhdanInput_ca`, `OAI.CoarseAssembly.publishedKazhdanInput_of_elementaryReduction_ca` and `OAI_NuclearUltrapower_SOS_bucket_support_original_ca` of this split import it.
-- source:
--   OpenAI, A counterexample to the coarse Novikov conjecture (result family 307), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 307; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/ComparatorChallenges/CoarseAssembly.lean; Apache License 2.0)

import Mathlib
import Definitions.hex_e3.hex_f2.Def_OAIQ229C015

section

attribute [-instance] _root_.OAI.NuclearUltrapower.strongDualInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
variable {α A : Type*} [DecidableEq α]

theorem support_compress_iff_ca (ps : Poly α) (g : α) :
    g ∈ (compress ps).map Prod.fst ↔ g ∈ ps.map Prod.fst := by
  sorry

end NuclearUltrapower.SOS

end

end OAI
end
