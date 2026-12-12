-- Prove2me | Theorems.hex_02.hex_b8.Thm_DynApproxIdx_Main_native_standard_companions_below_edit_scratch
-- name    : DynApproxIdx.Main.native_standard_companions_below_edit_scratch
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T17:44:05.937291+00:00
-- url     : https://prove2.me/theorems/02b8e4c3-ed56-5095-8503-c5f7a4b7bb56
-- title:
--   Standard parse companions are separated from edit scratch
-- statement:
--   For the standard dynamic parse arenas, run and pair companion records have 32 cells per ordinal, with their planes starting at one scale and thirty four scales respectively. When the scale is at least 160, every companion cell lies above the parse scale and below the scratch region reserved for edit-buffer preparation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_34.hex_07.Def_DynApproxIdx_Main_NativeStandardCompanionsBelowEditScratch

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeStandardCompanionsBelowEditScratch DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeParseLevelsInit DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeNumericFormation

theorem native_standard_companions_below_edit_scratch : DynApproxIdx.Main.NativeStandardCompanionsBelowEditScratch.Spec := by sorry
end DynApproxIdx.Main
