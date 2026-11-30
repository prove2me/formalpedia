-- Prove2me | Theorems.hex_36.hex_bf.Thm_MajorityDepthThree_Exact_Cover_case_S4_path
-- name    : MajorityDepthThree.Exact.Cover.case_S4_path
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:06.576533+00:00
-- url     : https://prove2.me/theorems/36bf9836-816b-590d-8a55-32890bb121cb
-- title:
--   Theorem 5.15 (S4): path of three pairs
-- statement:
--   Throughout, $V$ is a finite ground set of size $n$, $F$ is a valid monotone CNF on $V$ whose clauses have at most three variables, $\mathcal T(F)$ is its family of transversals (subsets of $V$ meeting every clause), $p=\sqrt{3/2}$, $r=p/2$, $q=1/p$, and $C_F=C_{\mathcal T(F)}(r,q)$ is the covering value. The induction hypothesis $\mathrm{IH}(n)$ says that every valid monotone CNF of width at most three on a ground set of size less than $n$ satisfies $C_G\le b(k)p^{|V(G)|}$, where $k$ is its number of 2-clauses and $b(0)=1$, $b(1)=c_1=\frac1{2-q}$, $b(2)=c_2=c_1^2$, $b(k)=c_3=r$ for $k\ge3$.
--
--   Assume $\mathrm{IH}(n)$, $F$ is reduced, $F$ contains $(ab),(bc),(cd)$ with $a,b,c,d$ distinct, and every 2-clause containing $b$ or $c$ is one of these three.
--
--   Then
--
--   $$C_F\le c_3\,p^{n}.$$
--
--   Section 5.6.3.3 (path of three pairs), including the five-restriction argument when $b,c$ occur in no other clause.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.17, Section 5.6.3.3

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem case_S4_path {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (hred : Reduced F) (a b c d : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h3 : (({c, d} : Finset α), (∅ : Finset α)) ∈ F)
    (honly : ∀ e ∈ F, e.1.card = 2 → (b ∈ e.1 ∨ c ∈ e.1) →
      e.1 = ({a, b} : Finset α) ∨ e.1 = ({b, c} : Finset α) ∨ e.1 = ({c, d} : Finset α)) :
    coverValue (transversals V F) r q ≤ c₃ * p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
