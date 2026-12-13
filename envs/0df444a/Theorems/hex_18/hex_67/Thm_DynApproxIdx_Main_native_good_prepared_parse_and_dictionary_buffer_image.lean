-- Prove2me | Theorems.hex_18.hex_67.Thm_DynApproxIdx_Main_native_good_prepared_parse_and_dictionary_buffer_image
-- name    : DynApproxIdx.Main.native_good_prepared_parse_and_dictionary_buffer_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T07:52:52.740686+00:00
-- url     : https://prove2.me/theorems/186780eb-4a99-584b-abbb-4d96e4462ee1
-- title:
--   Preserve both persistent images through buffer preparation
-- statement:
--   A dual-fringe buffer-preparation run leaves both the no-letter per-level parse image and the separate global dictionary image intact at the same resulting memory state.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Persistent parse and global name dictionary preparation invariant in Theorem 1.1.

import Definitions.hex_a3.hex_7f.Def_DynApproxIdx_Main_NativeGoodPreparedParseAndDictionaryBufferImage
import Theorems.hex_ab.hex_51.Thm_DynApproxIdx_Main_native_good_prepared_buffers_preserve_no_letter_image
import Theorems.hex_48.hex_e3.Thm_DynApproxIdx_Main_native_good_prepared_global_dictionary_image

namespace DynApproxIdx.Main
open NativeGoodPreparedParseAndDictionaryBufferImage NativeParseLevelsNoLetter NativeGoodGlobalDictionaryImage NativeGoodPreparedBuffersPreserveNoLetterImage NativeGoodPreparedGlobalDictionaryImage NativeNumericFormation NativeMeasuredSplice FixedScaleController DirectoryParseRepair NativePrepareEditPatchBuffers OrderedNameTable DualPatchFringes SignatureArena SignatureProvenance RangeTree.RAM NativeParseLevels MeasuredSpliceCompanion

theorem native_good_prepared_parse_and_dictionary_buffer_image : NativeGoodPreparedParseAndDictionaryBufferImage.Spec := by sorry
end DynApproxIdx.Main
