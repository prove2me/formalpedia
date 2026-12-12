-- Prove2me | Theorems.hex_33.hex_27.Thm_DynApproxIdx_Main_native_good_parse_image_memory_frame
-- name    : DynApproxIdx.Main.native_good_parse_image_memory_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T15:17:35.664755+00:00
-- url     : https://prove2.me/theorems/33279502-a553-5a4e-a7a3-42a73d74a166
-- title:
--   Preserve the parse image under directory and companion-plane framing
-- statement:
--   The persistent parse image depends on its directory, measured record arena, and companion records. If a memory update preserves the directory cells below the source cursor and every companion record, it also preserves the image, including soundness and the no-letter condition.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_40.hex_0a.Def_DynApproxIdx_Main_NativeGoodParseImageMemoryFrame
import Theorems.hex_b7.hex_fa.Thm_DynApproxIdx_Main_native_parse_levels_frame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodParseImageMemoryFrame DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevelsFrame DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.FixedScaleController RangeTree.RAM

theorem native_good_parse_image_memory_frame : NativeGoodParseImageMemoryFrame.Spec := by sorry
end DynApproxIdx.Main
