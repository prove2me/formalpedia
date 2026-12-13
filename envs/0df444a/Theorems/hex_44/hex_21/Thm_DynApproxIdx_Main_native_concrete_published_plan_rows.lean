-- Prove2me | Theorems.hex_44.hex_21.Thm_DynApproxIdx_Main_native_concrete_published_plan_rows
-- name    : DynApproxIdx.Main.native_concrete_published_plan_rows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T02:40:25.110226+00:00
-- url     : https://prove2.me/theorems/44219d6e-6e8a-5c45-8267-e88535f908bc
-- title:
--   A paired executor publication decodes to its localized patch
-- statement:
--   When the paired edit executor emits a plan, its spelling results identify the actual old and new physical row handles with the old and new token sequences of the localized parse patch. The new-side handles are interpreted after the old-side dictionary update.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing paired patch executor and localized parse-edit representation.

import Definitions.hex_92.hex_5e.Def_DynApproxIdx_Main_NativeConcretePublishedPlanRows
import Theorems.hex_3a.hex_99.Thm_DynApproxIdx_Main_native_concrete_plan_rows_realize_patch

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeConcretePublishedPlanRows DynApproxIdx.Main.NativeConcretePlanRowsRealizePatch DynApproxIdx.Main.NativeConcretePlanPatchRows DynApproxIdx.Main.NativeExecuteEditLayer DynApproxIdx.Main.NativeFinishEditPatch DynApproxIdx.Main.NativeReplacementTree DynApproxIdx.Main.NativeFaithfulExtend DynApproxIdx.Main.NumericParsePass

theorem native_concrete_published_plan_rows : NativeConcretePublishedPlanRows.Spec := by sorry
end DynApproxIdx.Main
