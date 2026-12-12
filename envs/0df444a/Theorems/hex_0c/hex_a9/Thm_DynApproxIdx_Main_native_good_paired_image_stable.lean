-- Prove2me | Theorems.hex_0c.hex_a9.Thm_DynApproxIdx_Main_native_good_paired_image_stable
-- name    : DynApproxIdx.Main.native_good_paired_image_stable
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T06:18:21.881235+00:00
-- url     : https://prove2.me/theorems/0ca974d3-76f0-5c05-aba9-65effd7c9c5a
-- title:
--   The fallback and parse portions of the good image survive the stable gate frame
-- statement:
--   The good-mode image can retain both its raw-text fallback state and its physical parse hierarchy. When a RAM transition preserves all high memory except the operation counter, the fallback facts and the parse directory, records, companions, and non-letter invariant remain valid.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; fast-path state and exact fallback state.

import Definitions.hex_0c.hex_25.Def_DynApproxIdx_Main_NativeGoodPairedImage

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPairedImage
theorem native_good_paired_image_stable : NativeGoodPairedImage.StableSpec := by sorry
end DynApproxIdx.Main
