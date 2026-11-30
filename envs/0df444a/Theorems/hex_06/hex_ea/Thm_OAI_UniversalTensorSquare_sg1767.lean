-- Prove2me | Theorems.hex_06.hex_ea.Thm_OAI_UniversalTensorSquare_sg1767
-- name    : OAI.UniversalTensorSquare.sg1767
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T21:35:02.398567+00:00
-- url     : https://prove2.me/theorems/06ea8a78-06e1-426c-a94f-859595a4a53c
-- title:
--   OAI.UniversalTensorSquare.sg1767: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.sg1767` of [lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes3.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes3.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns Saxl.Balance`):
--
--   ```lean
--   lemma sg1767 : RowSquare [6,2,1,1,1,1] [3,3,3,2,1]
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.RowSquare` (definitions bundle `OAIQ259US007` of this split).
--
--   **Used by.** The proofs of `OAI.UniversalTensorSquare.sg11279`, `OAI.UniversalTensorSquare.sg28208`, `OAI.UniversalTensorSquare.sg28688`, `OAI.UniversalTensorSquare.sg28920`, `OAI.UniversalTensorSquare.sg28988`, `OAI.UniversalTensorSquare.sg29008`, `OAI.UniversalTensorSquare.sg7365`, `OAI.UniversalTensorSquare.sg9528`, `OAI.UniversalTensorSquare.sg9745` and `OAI.UniversalTensorSquare.sg9761` of this split import it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Semigroup/SemigroupNodes3.lean (declaration OAI.UniversalTensorSquare.sg1767)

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

lemma sg1767 : RowSquare [6,2,1,1,1,1] [3,3,3,2,1] := by
  sorry

end UniversalTensorSquare
end
end

end OAI
end
