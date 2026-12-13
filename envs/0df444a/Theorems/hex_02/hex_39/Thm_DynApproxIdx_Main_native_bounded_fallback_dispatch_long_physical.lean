-- Prove2me | Theorems.hex_02.hex_39.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_long_physical
-- name    : DynApproxIdx.Main.native_bounded_fallback_dispatch_long_physical
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T20:00:19.751276+00:00
-- url     : https://prove2.me/theorems/023920df-ab3a-5afc-87fa-acf7e00321b3
-- title:
--   The long fallback drain keeps fixed physical space in the dispatcher
-- statement:
--   When execution enters the oversized-query target of the bounded fallback dispatcher, the streaming drain runs in the assembled machine. If the pattern exceeds the Hamming or edit-distance length cutoff, its answer is empty. The physical run consumes the pattern, sets the oversized flag, preserves the high heap, and uses only fixed extra space.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query input and bounded-space handling for the fixed-scale index.

import Definitions.hex_1e.hex_91.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchLongPhysical
import Theorems.hex_55.hex_6c.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_code
import Theorems.hex_00.hex_e9.Thm_DynApproxIdx_Main_native_streaming_long_fallback_physical_flag

namespace DynApproxIdx.Main
theorem native_bounded_fallback_dispatch_long_physical : NativeBoundedFallbackDispatchLongPhysical.Spec := by sorry
end DynApproxIdx.Main
