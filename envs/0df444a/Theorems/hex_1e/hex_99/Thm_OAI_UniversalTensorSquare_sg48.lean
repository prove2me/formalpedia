-- Prove2me | Theorems.hex_1e.hex_99.Thm_OAI_UniversalTensorSquare_sg48
-- name    : OAI.UniversalTensorSquare.sg48
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T22:17:44.134438+00:00
-- url     : https://prove2.me/theorems/1e99a288-d16a-4bcc-86a6-51705dc9016e
-- title:
--   OAI.UniversalTensorSquare.sg48: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg48` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupLocalLeaves.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupLocalLeaves.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg48 : RowSquare [4,1] [5]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree39_50All`, `OAI.UniversalTensorSquare.degreeTree43_316All`, `OAI.UniversalTensorSquare.degreeTree43_327All`, `OAI.UniversalTensorSquare.degreeTree43_340All`, `OAI.UniversalTensorSquare.degreeTree43_343All`, `OAI.UniversalTensorSquare.degreeTree43_377All`, `OAI.UniversalTensorSquare.degreeTree43_384All`, `OAI.UniversalTensorSquare.degreeTree43_86All`, `OAI.UniversalTensorSquare.degreeTree62_771All`, `OAI.UniversalTensorSquare.sg1176`, `OAI.UniversalTensorSquare.sg12669`, `OAI.UniversalTensorSquare.sg19572`, `OAI.UniversalTensorSquare.sg21125`, `OAI.UniversalTensorSquare.sg21131`, `OAI.UniversalTensorSquare.sg21134`, `OAI.UniversalTensorSquare.sg21135`, `OAI.UniversalTensorSquare.sg21257`, `OAI.UniversalTensorSquare.sg21261`, `OAI.UniversalTensorSquare.sg22428`, `OAI.UniversalTensorSquare.sg23558`, `OAI.UniversalTensorSquare.sg24766`, `OAI.UniversalTensorSquare.sg24799`, `OAI.UniversalTensorSquare.sg25093`, `OAI.UniversalTensorSquare.sg26783`, `OAI.UniversalTensorSquare.sg26976`, `OAI.UniversalTensorSquare.sg27051`, `OAI.UniversalTensorSquare.sg27080`, `OAI.UniversalTensorSquare.sg27162`, `OAI.UniversalTensorSquare.sg27187`, `OAI.UniversalTensorSquare.sg27330`, `OAI.UniversalTensorSquare.sg27654`, `OAI.UniversalTensorSquare.sg27658`, `OAI.UniversalTensorSquare.sg27714`, `OAI.UniversalTensorSquare.sg27764`, `OAI.UniversalTensorSquare.sg27803`, `OAI.UniversalTensorSquare.sg27946`, `OAI.UniversalTensorSquare.sg27994`, `OAI.UniversalTensorSquare.sg28146`, `OAI.UniversalTensorSquare.sg28156`, `OAI.UniversalTensorSquare.sg28172`, `OAI.UniversalTensorSquare.sg28438`, `OAI.UniversalTensorSquare.sg28456`, `OAI.UniversalTensorSquare.sg28469`, `OAI.UniversalTensorSquare.sg29154`, `OAI.UniversalTensorSquare.sg29180`, `OAI.UniversalTensorSquare.sg29958`, `OAI.UniversalTensorSquare.sg29986`, `OAI.UniversalTensorSquare.sg29987`, `OAI.UniversalTensorSquare.sg30706`, `OAI.UniversalTensorSquare.sg31146`, `OAI.UniversalTensorSquare.sg31181`, `OAI.UniversalTensorSquare.sg31253`, `OAI.UniversalTensorSquare.sg40325`, `OAI.UniversalTensorSquare.sg42859` and `OAI.UniversalTensorSquare.sg749` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupLocalLeaves.lean (declaration OAI.UniversalTensorSquare.sg48)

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

lemma sg48 : RowSquare [4,1] [5] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
