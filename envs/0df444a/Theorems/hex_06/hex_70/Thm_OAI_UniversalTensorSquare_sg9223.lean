-- Prove2me | Theorems.hex_06.hex_70.Thm_OAI_UniversalTensorSquare_sg9223
-- name    : OAI.UniversalTensorSquare.sg9223
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T22:51:57.156566+00:00
-- url     : https://prove2.me/theorems/06708b65-d9fe-479e-b3b9-f6f8310d28f2
-- title:
--   OAI.UniversalTensorSquare.sg9223: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg9223` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes21.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes21.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg9223 : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [5,5,5,3,3,1]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree43_191All`, `OAI.UniversalTensorSquare.degreeTree43_249All`, `OAI.UniversalTensorSquare.degreeTree43_251All`, `OAI.UniversalTensorSquare.degreeTree43_257All`, `OAI.UniversalTensorSquare.degreeTree43_302All`, `OAI.UniversalTensorSquare.sg25219`, `OAI.UniversalTensorSquare.sg26067`, `OAI.UniversalTensorSquare.sg26072`, `OAI.UniversalTensorSquare.sg26073`, `OAI.UniversalTensorSquare.sg26074`, `OAI.UniversalTensorSquare.sg26927` and `OAI.UniversalTensorSquare.sg27593` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes21.lean (declaration OAI.UniversalTensorSquare.sg9223)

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

lemma sg9223 : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [5,5,5,3,3,1] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
