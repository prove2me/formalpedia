-- Prove2me | Theorems.hex_46.hex_7d.Thm_DynApproxIdx_Main_native_bounded_fallback_long_route_code
-- name    : DynApproxIdx.Main.native_bounded_fallback_long_route_code
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T19:34:35.830264+00:00
-- url     : https://prove2.me/theorems/467d5d78-b7e3-57ec-b464-6500f3494587
-- title:
--   Locate the long streaming route in the compiled fallback query
-- statement:
--   The emitted bounded fallback query-input program contains the streaming long-route program at the calculated offset after the cutoff test, short-route code, and branch jump.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM simulation; physical fallback query dispatch.

import Definitions.hex_0d.hex_04.Def_DynApproxIdx_Main_NativeBoundedFallbackLongRouteCode

namespace DynApproxIdx.Main
open DynApproxIdx.Main DynApproxIdx.Main.NativeBoundedFallbackLongRouteCode DynApproxIdx.Main.NativeBoundedFallbackQueryInput DynApproxIdx.Main.NativeBoundedFallbackQueryRAM DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_bounded_fallback_long_route_code : NativeBoundedFallbackLongRouteCode.Spec := by sorry
end DynApproxIdx.Main
