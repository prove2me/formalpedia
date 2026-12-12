-- Prove2me | Theorems.hex_19.hex_c2.Thm_DynApproxIdx_Main_native_good_prepared_parse_frame_standard_application
-- name    : DynApproxIdx.Main.native_good_prepared_parse_frame_standard_application
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T13:50:20.988887+00:00
-- url     : https://prove2.me/theorems/19c234ca-3e46-56c4-91e1-136b2298c71d
-- title:
--   A standard parse image survives separated edit-start writes
-- statement:
--   For a nonempty standard run/pair parse image, suppose the fallback dictionary, width plane, and inverse region begin above the standard companion plane, and the fallback allocation is large enough to keep the middle edit buffers above parser scratch. Then a prepared edit preserves the parse image.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_67.hex_8f.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameStandardApplication
import Theorems.hex_b8.hex_06.Thm_DynApproxIdx_Main_native_good_prepared_parse_frame_standard import Theorems.hex_39.hex_d6.Thm_DynApproxIdx_Main_native_good_prepared_parse_frame_image_facts import Theorems.hex_b0.hex_a1.Thm_DynApproxIdx_Main_native_good_prepared_parse_frame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedParseFrameStandardApplication DynApproxIdx.Main.NativeGoodPreparedParseFrameStandard DynApproxIdx.Main.NativeGoodPreparedParseFrameImageFacts DynApproxIdx.Main.NativeGoodPreparedParseFrame DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevelsInit DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeEnterRejectedMode DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.ParseSymbol DynApproxIdx.Main.RangeTree.RAM

theorem native_good_prepared_parse_frame_standard_application :
    NativeGoodPreparedParseFrameStandardApplication.Spec := by sorry
end DynApproxIdx.Main
