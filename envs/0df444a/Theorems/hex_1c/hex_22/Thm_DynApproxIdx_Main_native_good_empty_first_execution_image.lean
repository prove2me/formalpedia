-- Prove2me | Theorems.hex_1c.hex_22.Thm_DynApproxIdx_Main_native_good_empty_first_execution_image
-- name    : DynApproxIdx.Main.native_good_empty_first_execution_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T19:05:06.52034+00:00
-- url     : https://prove2.me/theorems/1c227c99-9a27-516e-93a0-6aabc587392a
-- title:
--   The first insertion repairs its fringes and preserves the parse image
-- statement:
--   For an insertion into the initially empty text, the native handler installs disjoint old and new windows, executes the bounded dual-fringe repair, and leaves the initialized parse directory and companion records intact. The result includes the actual execution and the preserved no-letter parse image.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_f9.hex_19.Def_DynApproxIdx_Main_NativeGoodEmptyFirstExecutionImage
import Theorems.hex_0b.hex_3c.Thm_DynApproxIdx_Main_native_good_parse_image_dual_fringe_frame
import Theorems.hex_9b.hex_42.Thm_DynApproxIdx_Main_native_good_empty_first_edit_parse_image
import Theorems.hex_c5.hex_8c.Thm_DynApproxIdx_Main_native_good_empty_canonical_window
import Theorems.hex_67.hex_4c.Thm_DynApproxIdx_Main_native_good_distinct_patch_windows
import Theorems.hex_fc.hex_6f.Thm_DynApproxIdx_Main_native_good_distinct_pointer_install
import Theorems.hex_22.hex_bd.Thm_DynApproxIdx_Main_native_good_parse_image_header_update_frame
import Theorems.hex_b3.hex_cf.Thm_DynApproxIdx_Main_native_good_parse_image_pointer_frame
import Theorems.hex_8d.hex_d0.Thm_DynApproxIdx_Main_native_good_empty_context_edges
import Theorems.hex_9b.hex_2e.Thm_DynApproxIdx_Main_native_good_canonical_prepared_patch_execution
import Theorems.hex_e0.hex_d7.Thm_DynApproxIdx_Main_native_good_canonical_prepared_empty_context_input

namespace DynApproxIdx.Main
open NativeGoodEmptyFirstExecutionImage NativeGoodEmptyFirstExecution NativeGoodEmptyFirstEditParseImage NativeGoodEmptyCanonicalWindow NativeGoodCanonicalEditStartPrepared NativeParseLevelsNoLetter NativeParseLevels NativeParseLevelsInit NativeGoodTextImage NativeStartEditDirectory NativeGoodDistinctPatchWindows NativeGoodDistinctPointerInstall NativeGoodParseImagePointerFrame NativeGoodParseImageHeaderUpdateFrame NativeGoodParseImageDualFringeFrame NativeGoodEmptyContextEdges NativeGoodCanonicalPreparedPatchExecution NativeGoodCanonicalPreparedEmptyContextInput NativeGoodCanonicalPreparedPatchInput NativeNumericFormation NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion NativePatchRelay NativeLetterIngress NativeEditFringes DualPatchFringes NativeRunBoundaries NativeGoodEmptyLiveSeed NativeEnterRejectedMode OrderedNameTable SignatureArena PreparedParseContexts RangeTree.RAM

theorem native_good_empty_first_execution_image : NativeGoodEmptyFirstExecutionImage.Spec := by sorry
end DynApproxIdx.Main
