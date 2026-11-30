-- Prove2me | Theorems.hex_31.hex_c3.Thm_OAI_UniversalTensorSquare_eightCertificate2
-- name    : OAI.UniversalTensorSquare.eightCertificate2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-15T21:45:39.08887+00:00
-- url     : https://prove2.me/theorems/31c33cbe-af16-429b-9c1f-a9621db1e586
-- title:
--   OAI.UniversalTensorSquare.eightCertificate2: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.eightCertificate2` of [lean/OAI/RepresentationTheory/UniversalSquare/Finite/DegreeEight.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Finite/DegreeEight.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`, with `open Saxl Saxl.Columns`):
--
--   ```lean
--   lemma eightCertificate2 : contractionInteger [4,2,1,1] [4,2,1,1] [2,2,1,1,1,1]
--       (Equiv.refl (Fin 8)) eightPlaceB2 eightPlaceT2 eightFlag2 = -2
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.eightFlag2`, `OAI.UniversalTensorSquare.eightPlaceB2` and `OAI.UniversalTensorSquare.eightPlaceT2` (definitions bundle `OAIQ259US002` of this split); `OAI.Saxl.Columns.contractionInteger` (definitions bundle `OAIQ259US006` of this split).
--
--   **Used by.** The proof of `OAI.UniversalTensorSquare.eight_positive2` of this split imports it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Finite/DegreeEight.lean (declaration OAI.UniversalTensorSquare.eightCertificate2)

import Mathlib
import Definitions.hex_3a.hex_91.Def_OAIQ259US002
import Definitions.hex_b3.hex_02.Def_OAIQ259US006

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

open Saxl Saxl.Columns
namespace UniversalTensorSquare

lemma eightCertificate2 : contractionInteger [4,2,1,1] [4,2,1,1] [2,2,1,1,1,1]
    (Equiv.refl (Fin 8)) eightPlaceB2 eightPlaceT2 eightFlag2 = -2 := by
  sorry

end UniversalTensorSquare
end

end OAI
end
