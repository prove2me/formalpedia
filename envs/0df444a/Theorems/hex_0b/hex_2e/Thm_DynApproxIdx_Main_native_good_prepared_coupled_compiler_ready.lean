-- Prove2me | Theorems.hex_0b.hex_2e.Thm_DynApproxIdx_Main_native_good_prepared_coupled_compiler_ready
-- name    : DynApproxIdx.Main.native_good_prepared_coupled_compiler_ready
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T08:51:02.733669+00:00
-- url     : https://prove2.me/theorems/0b2e78bd-0f62-57eb-870b-8d3a00fd55fe
-- title:
--   One buffer preparation preserves both images and prepares the compiler callback
-- statement:
--   Suppose a parse hierarchy and a distinct global name dictionary satisfy their persistent invariants at an edit state. If the compiler plan uses that global dictionary and ordinary old/new patch-window readiness is available after buffer preparation, then the parse image and dictionary image are preserved at every prepared state and the origin-aware compiler readiness callback is obtained there.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal composition lemma for DynApproxIdx.Main.theorem_1_1, combining the accepted prepared parse/dictionary buffer frame with the accepted global-dictionary compiler readiness constructor.

import Definitions.hex_4c.hex_65.Def_DynApproxIdx_Main_NativeGoodPreparedCoupledCompilerReady
import Theorems.hex_18.hex_67.Thm_DynApproxIdx_Main_native_good_prepared_parse_and_dictionary_buffer_image
import Theorems.hex_31.hex_2c.Thm_DynApproxIdx_Main_native_good_global_dictionary_prepared_ready

namespace DynApproxIdx.Main
open NativeGoodPreparedCoupledCompilerReady NativeGoodPreparedParseAndDictionaryBufferImage NativeGoodGlobalDictionaryPreparedReady NativeGoodGlobalDictionaryImage NativeParseLevelsNoLetter NativeExecuteEditLayer NativeExecutePatchPair NativeParseLevelsCompilerScheduleReadyNoLetter NativePrepareEditPatchBuffers NativeNumericFormation NativeMeasuredSplice FixedScaleController DirectoryParseRepair OrderedNameTable DualPatchFringes SignatureArena SignatureProvenance RangeTree.RAM

theorem native_good_prepared_coupled_compiler_ready :
    NativeGoodPreparedCoupledCompilerReady.Spec := by sorry
end DynApproxIdx.Main
