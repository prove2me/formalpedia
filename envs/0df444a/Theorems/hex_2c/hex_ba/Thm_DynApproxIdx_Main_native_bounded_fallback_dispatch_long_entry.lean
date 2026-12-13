-- Prove2me | Theorems.hex_2c.hex_ba.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_long_entry
-- name    : DynApproxIdx.Main.native_bounded_fallback_dispatch_long_entry
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T20:35:17.429581+00:00
-- url     : https://prove2.me/theorems/2cbaa8f7-7b72-5a61-b684-4498ea916664
-- title:
--   The fallback dispatcher reaches the long route with a bounded query frame
-- statement:
--   From the residual fallback query entry, the cutoff computation and unsigned route test execute in the assembled dispatcher. For an oversized pattern, execution reaches the streaming-drain route while preserving the original bounded fallback query input invariant, before the drain consumes the pattern.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Concrete bounded-space query routing for the fixed-scale dynamic index.

import Definitions.hex_6e.hex_cd.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchLongEntry
import Theorems.hex_cf.hex_08.Thm_DynApproxIdx_Main_native_query_pattern_cutoff
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_19.hex_7a.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_branch

namespace DynApproxIdx.Main
theorem native_bounded_fallback_dispatch_long_entry : NativeBoundedFallbackDispatchLongEntry.Spec := by sorry
end DynApproxIdx.Main
