-- Prove2me | Theorems.hex_3a.hex_99.Thm_DynApproxIdx_Main_native_concrete_plan_rows_realize_patch
-- name    : DynApproxIdx.Main.native_concrete_plan_rows_realize_patch
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T02:37:36.286134+00:00
-- url     : https://prove2.me/theorems/3a996138-056b-5758-91d2-aba715b0e74a
-- title:
--   Packed old and new plan rows decode to the localized patch
-- statement:
--   For a paired edit plan, the concrete old rows and new rows recover exactly the old and new token sequences of the localized parse patch, provided the packed handles spell those sequences. The new-side handles are interpreted in the vocabulary after old-side publication.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing paired patch plan and ordered-name vocabulary representation.

import Definitions.hex_1a.hex_23.Def_DynApproxIdx_Main_NativeConcretePlanRowsRealizePatch
import Theorems.hex_d5.hex_e1.Thm_DynApproxIdx_Main_native_concrete_replacement_rows

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeConcretePlanRowsRealizePatch DynApproxIdx.Main.NativeConcretePlanPatchRows DynApproxIdx.Main.NativeExecuteEditLayer DynApproxIdx.Main.NativeExecutePatchPair DynApproxIdx.Main.NativeReplacementTree DynApproxIdx.Main.NumericParsePass DynApproxIdx.Main.NativeFaithfulExtend

theorem native_concrete_plan_rows_realize_patch : NativeConcretePlanRowsRealizePatch.Spec := by sorry
end DynApproxIdx.Main
