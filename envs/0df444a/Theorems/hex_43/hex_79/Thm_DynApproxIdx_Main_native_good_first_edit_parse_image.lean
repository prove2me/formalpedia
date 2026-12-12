-- Prove2me | Theorems.hex_43.hex_79.Thm_DynApproxIdx_Main_native_good_first_edit_parse_image
-- name    : DynApproxIdx.Main.native_good_first_edit_parse_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T15:39:55.318397+00:00
-- url     : https://prove2.me/theorems/4379d8d9-e85b-5cdd-9e02-6691acb65818
-- title:
--   Carry the initialized parse image across the first prepared edit
-- statement:
--   The good-edit ingress first writes five scalar setup cells, then runs the raw letter edit and installs the edit-directory controls. If the arena and source regions are separated from those writes as specified by the prepared-frame condition, the persistent parse image survives both prefixes. This supplies a post-edit image for the first parse repair.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_dd.hex_9d.Def_DynApproxIdx_Main_NativeGoodFirstEditParseImage
import Theorems.hex_79.hex_ca.Thm_DynApproxIdx_Main_native_good_parse_image_ingress_frame
import Theorems.hex_b0.hex_a1.Thm_DynApproxIdx_Main_native_good_prepared_parse_frame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodFirstEditParseImage DynApproxIdx.Main.NativeGoodParseImageIngressFrame DynApproxIdx.Main.NativeGoodPreparedParseFrame DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory RangeTree.RAM

theorem native_good_first_edit_parse_image : NativeGoodFirstEditParseImage.Spec := by sorry
end DynApproxIdx.Main
