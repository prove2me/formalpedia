-- Prove2me | Theorems.hex_0e.hex_3a.Thm_MajorityDepthThree_Exact_Cover_case_S1_triangle
-- name    : MajorityDepthThree.Exact.Cover.case_S1_triangle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:11.481504+00:00
-- url     : https://prove2.me/theorems/0e3aa20e-544e-5588-b6fa-cb541c16c22d
-- title:
--   Theorem 5.15 (S1): triangle configuration
-- statement:
--   Throughout, $V$ is a finite ground set of size $n$, $F$ is a valid monotone CNF on $V$ whose clauses have at most three variables, $\mathcal T(F)$ is its family of transversals (subsets of $V$ meeting every clause), $p=\sqrt{3/2}$, $r=p/2$, $q=1/p$, and $C_F=C_{\mathcal T(F)}(r,q)$ is the covering value. The induction hypothesis $\mathrm{IH}(n)$ says that every valid monotone CNF of width at most three on a ground set of size less than $n$ satisfies $C_G\le b(k)p^{|V(G)|}$, where $k$ is its number of 2-clauses and $b(0)=1$, $b(1)=c_1=\frac1{2-q}$, $b(2)=c_2=c_1^2$, $b(k)=c_3=r$ for $k\ge3$.
--
--   Assume $\mathrm{IH}(n)$, every clause of $F$ has exactly three variables, no two distinct clauses share two variables, every variable lies in at most two clauses, and $F$ contains $(abd),(bce),(acf)$ with six distinct variables.
--
--   Then
--
--   $$C_F\le p^{n}.$$
--
--   Section 5.7.3 (triangle configuration; thirteen restrictions).
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, pp.18-22, Section 5.7.3

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem case_S1_triangle {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (h3 : ∀ e ∈ F, e.1.card = 3)
    (hpair : ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → (e.1 ∩ e'.1).card ≤ 1)
    (hdeg : ∀ x : α, (F.filter (fun e => x ∈ e.1)).card ≤ 2)
    (a b c d e f : α) (hdist : [a, b, c, d, e, f].Nodup)
    (h1 : (({a, b, d} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({b, c, e} : Finset α), (∅ : Finset α)) ∈ F)
    (h3' : (({a, c, f} : Finset α), (∅ : Finset α)) ∈ F) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
