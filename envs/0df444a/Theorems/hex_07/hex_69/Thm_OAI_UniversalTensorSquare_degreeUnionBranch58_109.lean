-- Prove2me | Theorems.hex_07.hex_69.Thm_OAI_UniversalTensorSquare_degreeUnionBranch58_109
-- name    : OAI.UniversalTensorSquare.degreeUnionBranch58_109
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-19T04:34:14.646455+00:00
-- url     : https://prove2.me/theorems/07693da3-900c-416a-b755-4aa5def76eff
-- title:
--   OAI.UniversalTensorSquare.degreeUnionBranch58_109: intermediate lemma from OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.UniversalTensorSquares.universal_tensor_square`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Universal Tensor Squares for Symmetric Groups (result family 205)*, OpenAI Math Release, September 24, 2026, result family 205, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.UniversalTensorSquare.degreeUnionBranch58_109` of [lean/OAI/RepresentationTheory/UniversalSquare/Finite/DegreeLeaves58.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Finite/DegreeLeaves58.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.UniversalTensorSquare`):
--
--   ```lean
--   lemma degreeUnionBranch58_109 : checkRegionPrefixes (quickResidual 8 11 degreeQs58 degreeTree58) 12 34 12 degreeUnionState58_109 [12,12] = true
--   ```
--
--   **Definitions.** The statement is written with `OAI.UniversalTensorSquare.checkRegionPrefixes` (definitions bundle `OAIQ259US001` of this split); `OAI.UniversalTensorSquare.degreeQs58` (definitions bundle `OAIQ259US002` of this split); `OAI.UniversalTensorSquare.degreeTree58` (definitions bundle `OAIQ259US010` of this split); `OAI.UniversalTensorSquare.degreeUnionState58_109` (definitions bundle `OAIQ259US021` of this split); `OAI.UniversalTensorSquare.quickResidual` (definitions bundle `OAIQ259US022` of this split).
--
--   **Used by.** The proof of `OAI.UniversalTensorSquare.degreeUnionBranch58_100` of this split imports it.
-- source:
--   OpenAI, Universal Tensor Squares for Symmetric Groups (result family 205), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 205; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/RepresentationTheory/UniversalSquare/Finite/DegreeLeaves58.lean (declaration OAI.UniversalTensorSquare.degreeUnionBranch58_109)

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace UniversalTensorSquare

lemma degreeUnionBranch58_109 : checkRegionPrefixes (quickResidual 8 11 degreeQs58 degreeTree58) 12 34 12 degreeUnionState58_109 [12,12] = true := by
  sorry

end UniversalTensorSquare
end

end OAI
end
