-- Prove2me | Theorems.hex_1b.hex_3a.Thm_DynApproxIdx_Main_native_good_empty_first_compiler_input
-- name    : DynApproxIdx.Main.native_good_empty_first_compiler_input
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T16:27:17.791946+00:00
-- url     : https://prove2.me/theorems/1b3a2892-7da1-5113-819e-108521bc55ba
-- title:
--   Build the first parse repair input after the prepared insertion
-- statement:
--   For a first edit into an empty text, the prepared ingress initially points both patch windows to a common middle buffer. When one side is empty and the other has one letter, its words can be represented at two nearby disjoint addresses. Installing those addresses leaves the parse image intact; the prepared controls and the empty image then give the full first-level dual-fringe compiler input.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_6d.hex_43.Def_DynApproxIdx_Main_NativeGoodEmptyFirstCompilerInput
import Theorems.hex_67.hex_4c.Thm_DynApproxIdx_Main_native_good_distinct_patch_windows
import Theorems.hex_fc.hex_6f.Thm_DynApproxIdx_Main_native_good_distinct_pointer_install
import Theorems.hex_b3.hex_cf.Thm_DynApproxIdx_Main_native_good_parse_image_pointer_frame
import Theorems.hex_e0.hex_d7.Thm_DynApproxIdx_Main_native_good_canonical_prepared_empty_context_input

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodEmptyFirstCompilerInput DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativeGoodDistinctPatchWindows DynApproxIdx.Main.NativeGoodDistinctPointerInstall DynApproxIdx.Main.NativeGoodCanonicalPreparedEmptyContextInput DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchInput DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativePatchRelay DynApproxIdx.Main.NativeEditFringes DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.PreparedParseContexts RangeTree.RAM

theorem native_good_empty_first_compiler_input :
    NativeGoodEmptyFirstCompilerInput.Spec := by sorry
end DynApproxIdx.Main
