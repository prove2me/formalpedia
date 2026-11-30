-- Prove2me | Theorems.hex_11.hex_2e.Thm_OAI_UniversalTensorSquare_smallSupports13
-- name    : OAI.UniversalTensorSquare.smallSupports13
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T23:12:04.823555+00:00
-- url     : https://prove2.me/theorems/112e79d4-98c7-4448-a223-6b260367e8ca
-- title:
--   OAI.UniversalTensorSquare.smallSupports13: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.smallSupports13` of [lean/OAI/RepresentationTheory/UniversalSquare/Finite/NumericalDegree13.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Finite/NumericalDegree13.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma smallSupports13 : ∀ q ∈ smallKeys13, RowSquare [4,4,3,2] q
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.smallKeys13` (definitions bundle `OAIQ259US004` of this split); `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proof of `OAI.UniversalTensorSquare.degree_pos13` of this split imports it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Finite/NumericalDegree13.lean (declaration OAI.UniversalTensorSquare.smallSupports13)

import Mathlib
import Definitions.hex_7d.hex_31.Def_OAIQ259US004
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

lemma smallSupports13 : ∀ q ∈ smallKeys13, RowSquare [4,4,3,2] q := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
