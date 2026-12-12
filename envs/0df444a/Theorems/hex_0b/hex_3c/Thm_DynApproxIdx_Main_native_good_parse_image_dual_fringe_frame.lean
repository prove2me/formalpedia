-- Prove2me | Theorems.hex_0b.hex_3c.Thm_DynApproxIdx_Main_native_good_parse_image_dual_fringe_frame
-- name    : DynApproxIdx.Main.native_good_parse_image_dual_fringe_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T18:53:32.84287+00:00
-- url     : https://prove2.me/theorems/0b3c5356-f27a-57c3-8149-97e53dbcb8f3
-- title:
--   A standard dual-fringe repair preserves the persistent parse image
-- statement:
--   For standard alternating run/pair arenas, a dual-fringe repair preserves the stored parse image whenever its windows start beyond the scratch region. The repair may change its private scratch and patch-window cells, while the directory and measured companion records remain intact.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 3 and Appendix B. This is a physical memory-frame lemma for the parse representation used by the fixed-scale implementation.

import Definitions.hex_f5.hex_91.Def_DynApproxIdx_Main_NativeGoodParseImageDualFringeFrame
import Theorems.hex_33.hex_27.Thm_DynApproxIdx_Main_native_good_parse_image_memory_frame
import Theorems.hex_02.hex_b8.Thm_DynApproxIdx_Main_native_standard_companions_below_edit_scratch

namespace DynApproxIdx.Main
open NativeGoodParseImageDualFringeFrame NativeGoodParseImageMemoryFrame NativeParseLevelsNoLetter NativeParseLevels NativeParseLevelsInit NativeNumericFormation NativeMeasuredSplice NativeStandardCompanionsBelowEditScratch MeasuredSpliceCompanion DirectoryParseRepair DualPatchFringes RangeTree.RAM

theorem native_good_parse_image_dual_fringe_frame :
    NativeGoodParseImageDualFringeFrame.Spec := by sorry
end DynApproxIdx.Main
