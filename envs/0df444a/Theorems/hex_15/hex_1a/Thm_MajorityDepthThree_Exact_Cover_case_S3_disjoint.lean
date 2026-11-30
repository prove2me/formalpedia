-- Prove2me | Theorems.hex_15.hex_1a.Thm_MajorityDepthThree_Exact_Cover_case_S3_disjoint
-- name    : MajorityDepthThree.Exact.Cover.case_S3_disjoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:17:55.0824+00:00
-- url     : https://prove2.me/theorems/151aa3e9-4132-5f12-ac80-8fb48d11e34f
-- title:
--   Theorem 5.15 (S3): two disjoint 2-clauses
-- statement:
--   Throughout, $V$ is a finite ground set of size $n$, $F$ is a valid monotone CNF on $V$ whose clauses have at most three variables, $\mathcal T(F)$ is its family of transversals (subsets of $V$ meeting every clause), $p=\sqrt{3/2}$, $r=p/2$, $q=1/p$, and $C_F=C_{\mathcal T(F)}(r,q)$ is the covering value. The induction hypothesis $\mathrm{IH}(n)$ says that every valid monotone CNF of width at most three on a ground set of size less than $n$ satisfies $C_G\le b(k)p^{|V(G)|}$, where $k$ is its number of 2-clauses and $b(0)=1$, $b(1)=c_1=\frac1{2-q}$, $b(2)=c_2=c_1^2$, $b(k)=c_3=r$ for $k\ge3$.
--
--   Assume $\mathrm{IH}(n)$, $F$ is reduced, $F$ contains the disjoint 2-clauses $(ab)$ and $(cd)$ ($a,b,c,d$ distinct), and no 2-clause other than $(ab)$ contains $a$ or $b$.
--
--   Then
--
--   $$C_F\le c_2\,p^{n}.$$
--
--   Section 5.6.2, disjoint pairs.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.16, Section 5.6.2

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem case_S3_disjoint {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (hred : Reduced F) (a b c d : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({c, d} : Finset α), (∅ : Finset α)) ∈ F)
    (honly : ∀ e ∈ F, e.1.card = 2 → (a ∈ e.1 ∨ b ∈ e.1) →
      e = (({a, b} : Finset α), (∅ : Finset α))) :
    coverValue (transversals V F) r q ≤ c₂ * p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
