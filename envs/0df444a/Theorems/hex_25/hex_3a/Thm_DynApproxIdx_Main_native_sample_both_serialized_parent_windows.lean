-- Prove2me | Theorems.hex_25.hex_3a.Thm_DynApproxIdx_Main_native_sample_both_serialized_parent_windows
-- name    : DynApproxIdx.Main.native_sample_both_serialized_parent_windows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T18:30:46.296964+00:00
-- url     : https://prove2.me/theorems/253a74b0-0ac6-555d-99fe-8256471bba87
-- title:
--   Sample both old and new parent windows with one persistent cache
-- statement:
--   The old and new emitted parent identifiers are processed in physical order. The final cache and tape cursor equal the visit on their concatenation, including cached choices for every requested ID.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_de.hex_db.Def_DynApproxIdx_Main_NativePermanentPatchSidePair

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePermanentPatchSidePair

theorem native_sample_both_serialized_parent_windows : NativePermanentPatchSidePair.Spec := by sorry
end DynApproxIdx.Main
