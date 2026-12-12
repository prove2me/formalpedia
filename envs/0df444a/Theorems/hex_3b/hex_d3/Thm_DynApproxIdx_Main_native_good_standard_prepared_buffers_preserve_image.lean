-- Prove2me | Theorems.hex_3b.hex_d3.Thm_DynApproxIdx_Main_native_good_standard_prepared_buffers_preserve_image
-- name    : DynApproxIdx.Main.native_good_standard_prepared_buffers_preserve_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T17:48:05.197526+00:00
-- url     : https://prove2.me/theorems/3bd36ece-c4ee-5117-8f49-542710bbdded
-- title:
--   Standard-layout edit buffer preparation preserves the parse image
-- statement:
--   In the standard run and pair arenas, the companion planes are separated from the edit scratch region. Therefore, whenever the parse image is valid, its readiness bounds hold, and the two patch windows begin beyond the scratch boundary, a native edit-buffer preparation run preserves the full no-letter parse image. The result packages the memory-frame step in a form that can be used uniformly across levels.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_ff.hex_3b.Def_DynApproxIdx_Main_NativeGoodStandardPreparedBuffersPreserveImage
import Theorems.hex_ab.hex_51.Thm_DynApproxIdx_Main_native_good_prepared_buffers_preserve_no_letter_image
import Theorems.hex_02.hex_b8.Thm_DynApproxIdx_Main_native_standard_companions_below_edit_scratch

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodStandardPreparedBuffersPreserveImage DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeParseLevelsInit DynApproxIdx.Main.NativeGoodPreparedBuffersPreserveNoLetterImage DynApproxIdx.Main.NativeStandardCompanionsBelowEditScratch DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.NativePrepareEditPatchBuffers DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.DualPatchFringes

theorem native_good_standard_prepared_buffers_preserve_image : DynApproxIdx.Main.NativeGoodStandardPreparedBuffersPreserveImage.Spec := by sorry
end DynApproxIdx.Main
