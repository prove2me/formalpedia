-- Prove2me | Theorems.hex_3e.hex_8e.Thm_OAI_LaughlinFock_fourYNumber_14_13_3
-- name    : OAI.LaughlinFock.fourYNumber_14_13_3
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-28T18:12:45.272991+00:00
-- url     : https://prove2.me/theorems/3e8ed825-da24-4304-91fa-1b1d7a4aca7c
-- title:
--   OAI.LaughlinFock.fourYNumber_14_13_3: intermediate lemma from OpenAI, A Fock-space inequality and the Laughlin spectral gap
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.LaughlinFock.thm_fock`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A Fock-space inequality and the Laughlin spectral gap*, OpenAI Math Release, September 24, 2026, result family 269, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.LaughlinFock.fourYNumber_14_13_3` of [lean/OAI/Analysis/LaughlinFock/Certificate14Data.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/LaughlinFock/Certificate14Data.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.LaughlinFock`, with `open scoped BigOperators Matrix ComplexOrder`):
--
--   ```lean
--   theorem fourYNumber_14_13_3 :
--       (collectedFourPartsTrace 14 13 3 collectedFourData_14 : ℚ) / fourCommonDenominator = (-339970341033955238226872051943/3355443200000000000000000)
--   ```
--
--   **Definitions.** The statement is written with `OAI.LaughlinFock.fourCommonDenominator` (definitions bundle `OAIQ084L001` of this split); `OAI.LaughlinFock.collectedFourPartsTrace` (definitions bundle `OAIQ084L009` of this split); `OAI.LaughlinFock.collectedFourData_14` (definitions bundle `OAIQ084L022` of this split).
--
--   **Used by.** The proof of `OAI.LaughlinFock.fourYChecked_14` of this split imports it.
-- source:
--   OpenAI, A Fock-space inequality and the Laughlin spectral gap, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 269; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/LaughlinFock/Certificate14Data.lean (declaration OAI.LaughlinFock.fourYNumber_14_13_3)

import Mathlib
import Definitions.hex_4f.hex_a9.Def_OAIQ084L022

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace LaughlinFock
open scoped BigOperators Matrix ComplexOrder

theorem fourYNumber_14_13_3 :
    (collectedFourPartsTrace 14 13 3 collectedFourData_14 : ℚ) / fourCommonDenominator = (-339970341033955238226872051943/3355443200000000000000000) := by
  sorry

end LaughlinFock
end

end OAI
end
