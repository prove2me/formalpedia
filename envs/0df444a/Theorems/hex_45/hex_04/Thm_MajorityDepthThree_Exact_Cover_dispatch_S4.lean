-- Prove2me | Theorems.hex_45.hex_04.Thm_MajorityDepthThree_Exact_Cover_dispatch_S4
-- name    : MajorityDepthThree.Exact.Cover.dispatch_S4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:00.101428+00:00
-- url     : https://prove2.me/theorems/45044ced-201b-4887-8c2b-d337d45f5327
-- title:
--   Theorem 5.15 (S4): at least three 2-clauses
-- statement:
--   Throughout, $V$ is a finite ground set of size $n$, $F$ is a valid monotone CNF on $V$ whose clauses have at most three variables, $\mathcal T(F)$ is its family of transversals (subsets of $V$ meeting every clause), $p=\sqrt{3/2}$, $r=p/2$, $q=1/p$, and $C_F=C_{\mathcal T(F)}(r,q)$ is the covering value. The induction hypothesis $\mathrm{IH}(n)$ says that every valid monotone CNF of width at most three on a ground set of size less than $n$ satisfies $C_G\le b(k)p^{|V(G)|}$, where $k$ is its number of 2-clauses and $b(0)=1$, $b(1)=c_1=\frac1{2-q}$, $b(2)=c_2=c_1^2$, $b(k)=c_3=r$ for $k\ge3$.
--
--   Assume $\mathrm{IH}(n)$, $F$ is reduced and has at least three 2-clauses.
--
--   Then
--
--   $$C_F\le c_3\,p^{n}.$$
--
--   Statement S4 of Theorem 5.15 (Section 5.6.3): any three distinct 2-clauses form a star, triangle, path, adjacent pair plus disjoint pair, or three disjoint pairs.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, pp.16-18, Section 5.6.3

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem dispatch_S4 {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (hred : Reduced F) (h2 : 3 ≤ twoClauseCount F) :
    coverValue (transversals V F) r q ≤ c₃ * p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
