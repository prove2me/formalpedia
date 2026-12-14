-- Prove2me | Theorems.hex_09.hex_fe.Thm_DynApproxIdx_Main_native_fallback_window_budget
-- name    : DynApproxIdx.Main.native_fallback_window_budget
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:35:29.372967+00:00
-- url     : https://prove2.me/theorems/09fe95ad-31a2-5a63-aef2-03dbfd05f502
-- title:
--   Uniform time and space overhead of the bounded fallback
-- statement:
--   There is an absolute constant $D>0$ such that, writing $L=\log_2 s$, every restricted sequence with $k\ge1$ has fallback edit cost at most $DL^2$ and total fallback ledger charge excluding the preexisting index at most $DsL^2$. If the index already fits $KsFL^e$ with $c\ge1$, $F=c^kL^k/k!$ and $e\ge2$, then the entire ledger fits
--   $$(K+D)sFL^e.$$
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_5b.hex_cd.Def_DynApproxIdx_Main_NativeFallbackWindowBudget

namespace DynApproxIdx.Main

theorem native_fallback_window_budget : NativeFallbackWindowBudget.Spec := by sorry

end DynApproxIdx.Main
