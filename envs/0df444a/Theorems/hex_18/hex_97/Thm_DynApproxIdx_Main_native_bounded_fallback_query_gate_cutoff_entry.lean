-- Prove2me | Theorems.hex_18.hex_97.Thm_DynApproxIdx_Main_native_bounded_fallback_query_gate_cutoff_entry
-- name    : DynApproxIdx.Main.native_bounded_fallback_query_gate_cutoff_entry
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T22:36:06.231325+00:00
-- url     : https://prove2.me/theorems/1897feef-96a4-5fae-9ba5-40cc29467f78
-- title:
--   Carry the bounded cutoff input through the rejected-query gate
-- statement:
--   For a bounded query input, the gate that selects fallback preserves the encoded query parameters needed to compute the pattern cutoff. This lets the streaming dispatcher begin from the post-gate machine state.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9 and Appendix B.

import Definitions.hex_c9.hex_25.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryGateCutoffEntry

namespace DynApproxIdx.Main

theorem native_bounded_fallback_query_gate_cutoff_entry :
    NativeBoundedFallbackQueryGateCutoffEntry.Spec := by sorry

end DynApproxIdx.Main
