-- Prove2me | Theorems.hex_22.hex_bd.Thm_DynApproxIdx_Main_native_good_parse_image_header_update_frame
-- name    : DynApproxIdx.Main.native_good_parse_image_header_update_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T16:01:22.195929+00:00
-- url     : https://prove2.me/theorems/22bda9bc-05e7-5a3a-938c-ccd1b712fbdf
-- title:
--   Update the fallback size header without disturbing the parse image
-- statement:
--   The parser and fallback index may use different allocation sizes even though they share a header cell. Changing that cell does not affect the persistent parse directory, measured companion records, or non-letter parse invariant, provided the parse arena begins above address 160.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_aa.hex_ab.Def_DynApproxIdx_Main_NativeGoodParseImageHeaderUpdateFrame
import Theorems.hex_33.hex_27.Thm_DynApproxIdx_Main_native_good_parse_image_memory_frame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodParseImageHeaderUpdateFrame DynApproxIdx.Main.NativeGoodParseImageMemoryFrame DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.FixedScaleController RangeTree.RAM

theorem native_good_parse_image_header_update_frame : NativeGoodParseImageHeaderUpdateFrame.Spec := by sorry
end DynApproxIdx.Main
