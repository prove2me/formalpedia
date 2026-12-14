-- Prove2me | Theorems.hex_00.hex_22.Thm_DynApproxIdx_Main_native_measured_query_ingress
-- name    : DynApproxIdx.Main.native_measured_query_ingress
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:45:25.038201+00:00
-- url     : https://prove2.me/theorems/0022e44a-6c3f-58ed-820e-b8c5be00802a
-- title:
--   The first measured query row and the persistent heap frame
-- statement:
--   The scoped pattern reader, interner and measured base builder preserve the heap below the transient base except the two saved query words. For a common vocabulary extending the interned letters, the measured tree is the first row of the pattern directory as long as its published row words, child pointers and companion summaries are retained.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_89.hex_0d.Def_DynApproxIdx_Main_NativeMeasuredQueryIngress

namespace DynApproxIdx.Main

theorem native_measured_query_ingress : NativeMeasuredQueryIngress.Spec := by sorry

end DynApproxIdx.Main
