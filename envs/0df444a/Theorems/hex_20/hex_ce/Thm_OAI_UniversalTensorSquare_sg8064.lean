-- Prove2me | Theorems.hex_20.hex_ce.Thm_OAI_UniversalTensorSquare_sg8064
-- name    : OAI.UniversalTensorSquare.sg8064
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T22:46:34.765451+00:00
-- url     : https://prove2.me/theorems/20ce5215-cef5-41a2-9b6e-f37f80e05bc3
-- title:
--   OAI.UniversalTensorSquare.sg8064: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg8064` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes18.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes18.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg8064 : RowSquare [3,3,2,2,2,2,1,1,1,1,1,1,1] [8,3,3,3,3,1]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.degreeTree62_795All`, `OAI.UniversalTensorSquare.sg40482`, `OAI.UniversalTensorSquare.sg40484`, `OAI.UniversalTensorSquare.sg40485`, `OAI.UniversalTensorSquare.sg40611`, `OAI.UniversalTensorSquare.sg40622`, `OAI.UniversalTensorSquare.sg40623`, `OAI.UniversalTensorSquare.sg40708`, `OAI.UniversalTensorSquare.sg40724`, `OAI.UniversalTensorSquare.sg40726`, `OAI.UniversalTensorSquare.sg40727`, `OAI.UniversalTensorSquare.sg40749`, `OAI.UniversalTensorSquare.sg40758`, `OAI.UniversalTensorSquare.sg40760` and `OAI.UniversalTensorSquare.sg40761` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes18.lean (declaration OAI.UniversalTensorSquare.sg8064)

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

lemma sg8064 : RowSquare [3,3,2,2,2,2,1,1,1,1,1,1,1] [8,3,3,3,3,1] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
