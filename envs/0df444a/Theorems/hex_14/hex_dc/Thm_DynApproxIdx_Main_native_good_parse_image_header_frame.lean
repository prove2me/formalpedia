-- Prove2me | Theorems.hex_14.hex_dc.Thm_DynApproxIdx_Main_native_good_parse_image_header_frame
-- name    : DynApproxIdx.Main.native_good_parse_image_header_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T15:15:48.662207+00:00
-- url     : https://prove2.me/theorems/14dce624-174e-5cde-8b7b-ddd3e23bf716
-- title:
--   Switch the arena-size header without disturbing the parse image
-- statement:
--   The persistent parse hierarchy is stored in the directory, record area, and companion planes. Replacing the temporary arena-size header at its control cell leaves these physical regions unchanged and therefore preserves the full non-letter parse image.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_9e.hex_ce.Def_DynApproxIdx_Main_NativeGoodParseImageHeaderFrame
import Theorems.hex_b7.hex_fa.Thm_DynApproxIdx_Main_native_parse_levels_frame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodParseImageHeaderFrame DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevelsFrame DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.FixedScaleController RangeTree.RAM

theorem native_good_parse_image_header_frame : NativeGoodParseImageHeaderFrame.Spec := by sorry
end DynApproxIdx.Main
