-- Prove2me | Theorems.hex_01.hex_f5.Thm_DynApproxIdx_Main_native_bounded_fallback_long_route_at
-- name    : DynApproxIdx.Main.native_bounded_fallback_long_route_at
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T19:36:36.414759+00:00
-- url     : https://prove2.me/theorems/01f52443-0382-51ea-9a14-b4db62180ad2
-- title:
--   Locate the long fallback branch in the enclosing machine code
-- statement:
--   If an assembled program contains the full bounded fallback query-input code at its entry, then it contains the streaming long-route code at the corresponding absolute program counter.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM simulation; physical fallback query dispatch.

import Definitions.hex_60.hex_24.Def_DynApproxIdx_Main_NativeBoundedFallbackLongRouteAt
import Theorems.hex_46.hex_7d.Thm_DynApproxIdx_Main_native_bounded_fallback_long_route_code

namespace DynApproxIdx.Main
open DynApproxIdx.Main DynApproxIdx.Main.NativeBoundedFallbackLongRouteAt DynApproxIdx.Main.NativeBoundedFallbackQueryInput DynApproxIdx.Main.NativeBoundedFallbackLongRouteCode DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_bounded_fallback_long_route_at : NativeBoundedFallbackLongRouteAt.Spec := by sorry
end DynApproxIdx.Main
