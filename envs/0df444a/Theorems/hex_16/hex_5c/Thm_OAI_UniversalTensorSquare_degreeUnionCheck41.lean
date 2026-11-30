-- Prove2me | Theorems.hex_16.hex_5c.Thm_OAI_UniversalTensorSquare_degreeUnionCheck41
-- name    : OAI.UniversalTensorSquare.degreeUnionCheck41
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-18T14:01:34.453547+00:00
-- url     : https://prove2.me/theorems/165c5612-3a99-4010-933a-7b02812860d8
-- title:
--   OAI.UniversalTensorSquare.degreeUnionCheck41: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.degreeUnionCheck41` of [lean/OAI/RepresentationTheory/UniversalSquare/Finite/DegreeRegions41.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Finite/DegreeRegions41.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`):
--
--   ```lean
--   lemma degreeUnionCheck41 : ∀ h ≤ 21,
--       checkRegionPrefixes (quickResidual 6 10 degreeQs41 degreeTree41) h 41 21 degreeHalfRegions41 [] = true
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.checkRegionPrefixes` (definitions bundle `OAIQ259US001` of this split); `OAI.UniversalTensorSquare.degreeQs41` (definitions bundle `OAIQ259US002` of this split); `OAI.UniversalTensorSquare.degreeHalfRegions41` (definitions bundle `OAIQ259US007` of this split); `OAI.UniversalTensorSquare.degreeTree41` (definitions bundle `OAIQ259US009` of this split); `OAI.UniversalTensorSquare.quickResidual` (definitions bundle `OAIQ259US022` of this split).
--
--   **Used by.** The proof of `OAI.UniversalTensorSquare.degree_pos41` of this split imports it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Finite/DegreeRegions41.lean (declaration OAI.UniversalTensorSquare.degreeUnionCheck41)

import Mathlib
import Definitions.hex_c2.hex_a0.Def_OAIQ259US009
import Definitions.hex_54.hex_41.Def_OAIQ259US022

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace UniversalTensorSquare

lemma degreeUnionCheck41 : ∀ h ≤ 21,
    checkRegionPrefixes (quickResidual 6 10 degreeQs41 degreeTree41) h 41 21 degreeHalfRegions41 [] = true := by
  sorry

end UniversalTensorSquare
end

end OAI
end
