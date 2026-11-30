-- Prove2me | Theorems.hex_36.hex_f2.Thm_OAI_UniversalTensorSquare_sg8051
-- name    : OAI.UniversalTensorSquare.sg8051
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T22:45:52.635585+00:00
-- url     : https://prove2.me/theorems/36f22b25-eaf4-4c8f-9def-b83cb7de6ee4
-- title:
--   OAI.UniversalTensorSquare.sg8051: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg8051` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes18.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes18.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg8051 : RowSquare [3,3,2,2,2,2,1,1,1,1,1,1,1] [7,6,2,2,2,2]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree62_644All`, `OAI.UniversalTensorSquare.degreeTree62_915All`, `OAI.UniversalTensorSquare.degreeTree62_917All`, `OAI.UniversalTensorSquare.degreeTree62_918All`, `OAI.UniversalTensorSquare.sg38967`, `OAI.UniversalTensorSquare.sg38970`, `OAI.UniversalTensorSquare.sg38972`, `OAI.UniversalTensorSquare.sg39021`, `OAI.UniversalTensorSquare.sg39042`, `OAI.UniversalTensorSquare.sg39044`, `OAI.UniversalTensorSquare.sg39046`, `OAI.UniversalTensorSquare.sg39107`, `OAI.UniversalTensorSquare.sg39110`, `OAI.UniversalTensorSquare.sg39112` and `OAI.UniversalTensorSquare.sg42559` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes18.lean (declaration OAI.UniversalTensorSquare.sg8051)

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg8051 : RowSquare [3,3,2,2,2,2,1,1,1,1,1,1,1] [7,6,2,2,2,2] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
