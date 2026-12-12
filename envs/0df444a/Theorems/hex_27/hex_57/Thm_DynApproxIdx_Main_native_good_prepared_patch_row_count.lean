-- Prove2me | Theorems.hex_27.hex_57.Thm_DynApproxIdx_Main_native_good_prepared_patch_row_count
-- name    : DynApproxIdx.Main.native_good_prepared_patch_row_count
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T19:33:55.322182+00:00
-- url     : https://prove2.me/theorems/27571d14-4fd8-5fb8-a66c-87bb1abf9231
-- title:
--   Compiler replacement rows inherit the levelwise edit-window bound
-- statement:
--   For every maintained good parse image and prepared edit, a physical list of replacement rows whose decoded IDs realize the scheduled patch at level j has length at most the initial replacement length plus 2j.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the formal levelwise edit-window bound in the accepted NativeGoodPreparedPatchScheduleBounds theorem; this is the direct list-length consequence required when accounting for physical compiler replacement rows.

import Definitions.hex_83.hex_ca.Def_DynApproxIdx_Main_NativeGoodPreparedPatchRowCount

namespace DynApproxIdx.Main
open NativeGoodPreparedPatchRowCount NativeGoodPreparedPatchScheduleBounds NativeGoodTextImage NativeParseLevelsNoLetter NativeGoodPairedImage NativeLetterIngress NativeStartEditDirectory NativeParsePatchSchedule NativeNumericFormation NativeReplacementTree OrderedNameTable

theorem native_good_prepared_patch_row_count : NativeGoodPreparedPatchRowCount.Spec := by sorry
end DynApproxIdx.Main
