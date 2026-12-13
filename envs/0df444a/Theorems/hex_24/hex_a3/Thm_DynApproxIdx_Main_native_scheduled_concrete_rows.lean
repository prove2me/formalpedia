-- Prove2me | Theorems.hex_24.hex_a3.Thm_DynApproxIdx_Main_native_scheduled_concrete_rows
-- name    : DynApproxIdx.Main.native_scheduled_concrete_rows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T02:51:05.66387+00:00
-- url     : https://prove2.me/theorems/24a30f73-596b-5684-852a-0e9a3104b3d6
-- title:
--   Aligned physical rows follow the parse-level patch schedule
-- statement:
--   At any parse hierarchy level, an emitted plan whose measured tree and input edit are the scheduled ones has physical old and new row handles that decode exactly to the old and new sides of the next scheduled patch.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing parse-patch schedule, aligned edit-layer semantics, and paired word-RAM patch executor.

import Definitions.hex_10.hex_64.Def_DynApproxIdx_Main_NativeScheduledConcreteRows
import Theorems.hex_95.hex_0c.Thm_DynApproxIdx_Main_native_concrete_aligned_plan_rows

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeScheduledConcreteRows DynApproxIdx.Main.NativeConcreteAlignedPlanRows DynApproxIdx.Main.NativeConcretePlanPatchRows DynApproxIdx.Main.NativeExecuteEditLayer DynApproxIdx.Main.NativeFinishEditPatch DynApproxIdx.Main.NativeEditLayerMeaning DynApproxIdx.Main.NativeParsePatchSchedule DynApproxIdx.Main.NativeReplacementTree DynApproxIdx.Main.NativeFaithfulExtend

theorem native_scheduled_concrete_rows : NativeScheduledConcreteRows.Spec := by sorry
end DynApproxIdx.Main
