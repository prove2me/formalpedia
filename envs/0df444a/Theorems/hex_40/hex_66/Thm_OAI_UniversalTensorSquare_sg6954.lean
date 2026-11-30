-- Prove2me | Theorems.hex_40.hex_66.Thm_OAI_UniversalTensorSquare_sg6954
-- name    : OAI.UniversalTensorSquare.sg6954
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-17T23:10:31.660744+00:00
-- url     : https://prove2.me/theorems/4066c51e-6cd8-4ff6-bda3-af2ae74fd111
-- title:
--   OAI.UniversalTensorSquare.sg6954: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg6954` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes16.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes16.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg6954 : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [5,5,4,4,2]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.sg10381`, `OAI.UniversalTensorSquare.sg26490`, `OAI.UniversalTensorSquare.sg26650`, `OAI.UniversalTensorSquare.sg29711`, `OAI.UniversalTensorSquare.sg30389`, `OAI.UniversalTensorSquare.sg30435`, `OAI.UniversalTensorSquare.sg30541` and `OAI.UniversalTensorSquare.sg30951` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes16.lean (declaration OAI.UniversalTensorSquare.sg6954)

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

lemma sg6954 : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [5,5,4,4,2] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
