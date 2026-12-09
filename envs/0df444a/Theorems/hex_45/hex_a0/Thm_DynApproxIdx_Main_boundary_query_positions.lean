-- Prove2me | Theorems.hex_45.hex_a0.Thm_DynApproxIdx_Main_boundary_query_positions
-- name    : DynApproxIdx.Main.boundary_query_positions
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T13:52:01.89715+00:00
-- url     : https://prove2.me/theorems/45a04dbf-4928-5f87-99b0-be2e33e5ed70
-- title:
--   Direct boundary ranges for fixed-scale Hamming and edit queries
-- statement:
--   Let $m$ and $t$ be the pattern and text lengths. A Hamming query has no starts if $m>t$. If $m\leq t$ and $m\leq k$, its starts are exactly $0,\ldots,t-m$. An edit query has no starts if $m>t+k$, and every position $0,\ldots,t$ is a start if $m\leq k$. In the intermediate overlong edit case $t<m\leq t+k$, the start set is contained in $0,\ldots,t+k-m$ and has at most $k$ elements. These are the direct query cases before the anchored data structures are used.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, Query algorithm, p. 46 (PDF p. 48), lines 1881–91.

import Definitions.hex_7c.hex_12.Def_DynApproxIdx_Main_WindowSearch

namespace DynApproxIdx.Main

theorem boundary_query_positions (k : ℕ) (P T : List ℕ) :
    (T.length < P.length → occurrenceStarts k P T .allH = ∅) ∧
    (P.length ≤ T.length → P.length ≤ k →
      occurrenceStarts k P T .allH = Finset.range (T.length-P.length+1)) ∧
    (T.length+k < P.length → occurrenceStarts k P T .allE = ∅) ∧
    (P.length ≤ k → occurrenceStarts k P T .allE = Finset.range (T.length+1)) ∧
    (T.length < P.length → P.length ≤ T.length+k →
      occurrenceStarts k P T .allE ⊆ Finset.range (T.length+k-P.length+1) ∧
      (occurrenceStarts k P T .allE).card ≤ k) := by sorry

end DynApproxIdx.Main
