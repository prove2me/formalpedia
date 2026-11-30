-- Prove2me | Theorems.hex_40.hex_44.Thm_CountingLinExt33_total_state_bound
-- name    : CountingLinExt33.total_state_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:27:03.446426+00:00
-- url     : https://prove2.me/theorems/4044a336-155a-435a-a2a6-fd8a8453b126
-- title:
--   §5 — the total number of DP states over all patterns is at most $(n+1)\,33^{n/6}$
-- statement:
--   Let $P$ be an $n$-element poset and let $V=B\sqcup R\sqcup C$ be a decomposition of the comparability graph $G(P)$ as in Lemma 6 ($B$ independent, $R=N_{G(P)}(B)$, $|B|\ge5|R|$, with a map $f$ on $C$), together with a partition of $C$ into star blocks as in Lemma 7. Assume $s=|Y|\le r/2$, where $r=|R|$ (which holds for $P$ or for its dual). Then the total number of states of the deadline dynamic program over all compatible patterns is at most
--   $$(n+1)\,33^{|C|/6}\,33^{(b+r)/6}=(n+1)\,33^{n/6}.$$
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §5, pp. 9–10 (proof of Theorem 1, the final display)

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem total_state_bound (n : ℕ) (P : PartialOrder (Fin n)) (B R C : Finset (Fin n))
    (f : Fin n → Fin n) (hdec : IsFlowDecomposition (comparability P) B R C f)
    (blocks : Finset (Finset (Fin n)))
    (hblocks : IsStarPartition (comparability P) C blocks)
    (hs : 2 * (upperCore P B).card ≤ R.card) :
    (totalStates P B : ℝ) ≤ ((n : ℝ) + 1) * (33 : ℝ) ^ ((n : ℝ) / 6) := by sorry

end CountingLinExt33
