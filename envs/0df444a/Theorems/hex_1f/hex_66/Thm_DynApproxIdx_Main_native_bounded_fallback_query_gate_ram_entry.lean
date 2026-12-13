-- Prove2me | Theorems.hex_1f.hex_66.Thm_DynApproxIdx_Main_native_bounded_fallback_query_gate_ram_entry
-- name    : DynApproxIdx.Main.native_bounded_fallback_query_gate_ram_entry
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T22:41:47.956598+00:00
-- url     : https://prove2.me/theorems/1f66a113-946b-5f5a-becb-f08066e0b2f3
-- title:
--   Enter the bounded fallback dispatcher after the rejection gate
-- statement:
--   The rejected-query gate moves a bounded query RAM input to the dispatcher entry, preserving both the snapshot reader callback and the machine registers needed to compute the cutoff.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9 and Appendix B.

import Definitions.hex_b7.hex_1a.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryGateRAMEntry

namespace DynApproxIdx.Main

theorem native_bounded_fallback_query_gate_ram_entry : NativeBoundedFallbackQueryGateRAMEntry.Spec := by sorry

end DynApproxIdx.Main
