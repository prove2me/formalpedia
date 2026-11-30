-- Prove2me | Theorems.hex_0e.hex_e1.Thm_OAI_MUB6_TaoCertificate_combined474_zero_e
-- name    : OAI.MUB6.TaoCertificate.combined474_zero_e
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-06T08:38:03.460502+00:00
-- url     : https://prove2.me/theorems/0ee152cd-3b1b-4afe-8258-02a62c248677
-- title:
--   OAI.MUB6.TaoCertificate.combined474_zero_e: intermediate lemma from OpenAI, The maximum number of mutually unbiased bases in dimension six
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MUB6.fourier_and_family_bound`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The maximum number of mutually unbiased bases in dimension six*, OpenAI Math Release, September 24, 2026, result family 266, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MUB6.TaoCertificate.combined474_zero` of [lean/OAI/Analysis/MutuallyUnbiased/TaoCertificate/Merge59.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/TaoCertificate/Merge59.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MUB6.TaoCertificate`, with `open TaoArithmetic`):
--
--   ```lean
--   theorem combined474_zero_e (f : Charge → ℂ)
--       (hcross : ∀ a c, Balanced a → Balanced c →
--         offDiagSum (fun i j => f (a + difference i j) *
--           star (g tao (c + difference i j))) = 0) :
--       Certificate.Integer.Sparse.eval combined474 (momentValues f) = 0
--   ```
--
--   **Definitions.** The statement is written with `OAI.MUB6.Balanced`, `OAI.MUB6.offDiagSum` and `OAI.MUB6.Certificate.Integer.Sparse.eval` (definitions bundle `OAIQ106E000` of this split); `OAI.MUB6.difference` and `OAI.MUB6.TaoArithmetic.momentValues` (definitions bundle `OAIQ106E140` of this split); `OAI.MUB6.TaoCertificate.combined474` (definitions bundle `OAIQ106E164` of this split); `OAI.MUB6.Charge`, `OAI.MUB6.Coord`, `OAI.MUB6.g` and `OAI.MUB6.tao` (the published bundle `Def_MUBSix`).
--
--   **Used by.** The proof of `OAI.MUB6.complete_family_square_not_hadamard_e` of this split imports it.
-- source:
--   OpenAI, The maximum number of mutually unbiased bases in dimension six, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 266; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/TaoCertificate/Merge59.lean (declaration OAI.MUB6.TaoCertificate.combined474_zero)

import Mathlib
import Definitions.hex_17.hex_08.Def_MUBSix
import Definitions.hex_73.hex_52.Def_OAIQ106E164

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.TaoCertificate
open TaoArithmetic

theorem combined474_zero_e (f : Charge → ℂ)
    (hcross : ∀ a c, Balanced a → Balanced c →
      offDiagSum (fun i j => f (a + difference i j) *
        star (g tao (c + difference i j))) = 0) :
    Certificate.Integer.Sparse.eval combined474 (momentValues f) = 0 := by
  sorry

end MUB6.TaoCertificate

end OAI
end
