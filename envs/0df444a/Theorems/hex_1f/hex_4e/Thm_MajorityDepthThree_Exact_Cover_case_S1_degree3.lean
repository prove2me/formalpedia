-- Prove2me | Theorems.hex_1f.hex_4e.Thm_MajorityDepthThree_Exact_Cover_case_S1_degree3
-- name    : MajorityDepthThree.Exact.Cover.case_S1_degree3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:23.716268+00:00
-- url     : https://prove2.me/theorems/1f4ebc36-ba94-5947-81d5-76d0df97966d
-- title:
--   Theorem 5.15 (S1): variable of degree three
-- statement:
--   Throughout, $V$ is a finite ground set of size $n$, $F$ is a valid monotone CNF on $V$ whose clauses have at most three variables, $\mathcal T(F)$ is its family of transversals (subsets of $V$ meeting every clause), $p=\sqrt{3/2}$, $r=p/2$, $q=1/p$, and $C_F=C_{\mathcal T(F)}(r,q)$ is the covering value. The induction hypothesis $\mathrm{IH}(n)$ says that every valid monotone CNF of width at most three on a ground set of size less than $n$ satisfies $C_G\le b(k)p^{|V(G)|}$, where $k$ is its number of 2-clauses and $b(0)=1$, $b(1)=c_1=\frac1{2-q}$, $b(2)=c_2=c_1^2$, $b(k)=c_3=r$ for $k\ge3$.
--
--   Assume $\mathrm{IH}(n)$ and that $F$ contains $(abc),(ade),(afg)$ with seven distinct variables.
--
--   Then
--
--   $$C_F\le p^{n}.$$
--
--   Section 5.7.2 (a variable of degree at least three).
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.18, Section 5.7.2

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem case_S1_degree3 {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (a b c d e f g : α) (hdist : [a, b, c, d, e, f, g].Nodup)
    (h1 : (({a, b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({a, d, e} : Finset α), (∅ : Finset α)) ∈ F)
    (h3 : (({a, f, g} : Finset α), (∅ : Finset α)) ∈ F) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
