-- Prove2me | Theorems.hex_44.hex_b7.Thm_OAI_UniversalTensorSquare_sg1428
-- name    : OAI.UniversalTensorSquare.sg1428
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T21:18:09.948462+00:00
-- url     : https://prove2.me/theorems/44b70313-9491-46c2-bdc3-f0a7ddffa6f2
-- title:
--   OAI.UniversalTensorSquare.sg1428: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg1428` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes2.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes2.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg1428 : RowSquare [6,3,1,1] [4,2,1,1,1,1,1]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree62_812All`, `OAI.UniversalTensorSquare.degreeTree62_813All`, `OAI.UniversalTensorSquare.degreeTree62_864All`, `OAI.UniversalTensorSquare.degreeTree62_867All`, `OAI.UniversalTensorSquare.degreeTree62_869All`, `OAI.UniversalTensorSquare.degreeTree62_915All`, `OAI.UniversalTensorSquare.sg23788`, `OAI.UniversalTensorSquare.sg25451`, `OAI.UniversalTensorSquare.sg25799`, `OAI.UniversalTensorSquare.sg29527`, `OAI.UniversalTensorSquare.sg29528`, `OAI.UniversalTensorSquare.sg29700`, `OAI.UniversalTensorSquare.sg42125` and `OAI.UniversalTensorSquare.sg42132` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes2.lean (declaration OAI.UniversalTensorSquare.sg1428)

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

lemma sg1428 : RowSquare [6,3,1,1] [4,2,1,1,1,1,1] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
