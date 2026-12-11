-- Prove2me | Theorems.hex_00.hex_d0.Thm_DynApproxIdx_Main_native_prepare_partition_from_serialized_arm_frame
-- name    : DynApproxIdx.Main.native_prepare_partition_from_serialized_arm_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:47:32.277637+00:00
-- url     : https://prove2.me/theorems/00d01cb9-7159-557c-8842-c2f8dd172ac7
-- title:
--   Preserve the fringe invocation read spans during side preparation
-- statement:
--   The partition preparation from a serialized arm additionally preserves every high word outside its compact records, selected side cells, and exact journal, and every low register outside its stated scratch set.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Journaled random partition preparation for two-fringe substring recompression.

import Definitions.hex_3a.hex_c8.Def_DynApproxIdx_Main_NativeSerializedSideFrame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePrepareSerializedSidePlan

theorem native_prepare_partition_from_serialized_arm_frame : NativePrepareSerializedSidePlan.FrameSpec := by sorry
end DynApproxIdx.Main
