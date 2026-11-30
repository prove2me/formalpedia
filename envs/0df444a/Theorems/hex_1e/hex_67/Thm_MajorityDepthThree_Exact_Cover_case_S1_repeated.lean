-- Prove2me | Theorems.hex_1e.hex_67.Thm_MajorityDepthThree_Exact_Cover_case_S1_repeated
-- name    : MajorityDepthThree.Exact.Cover.case_S1_repeated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:16.557799+00:00
-- url     : https://prove2.me/theorems/1e670cdb-015e-5bfd-be05-62a565543a15
-- title:
--   Theorem 5.15 (S1): repeated pair
-- statement:
--   Throughout, $V$ is a finite ground set of size $n$, $F$ is a valid monotone CNF on $V$ whose clauses have at most three variables, $\mathcal T(F)$ is its family of transversals (subsets of $V$ meeting every clause), $p=\sqrt{3/2}$, $r=p/2$, $q=1/p$, and $C_F=C_{\mathcal T(F)}(r,q)$ is the covering value. The induction hypothesis $\mathrm{IH}(n)$ says that every valid monotone CNF of width at most three on a ground set of size less than $n$ satisfies $C_G\le b(k)p^{|V(G)|}$, where $k$ is its number of 2-clauses and $b(0)=1$, $b(1)=c_1=\frac1{2-q}$, $b(2)=c_2=c_1^2$, $b(k)=c_3=r$ for $k\ge3$.
--
--   Assume $\mathrm{IH}(n)$, every clause of $F$ has exactly three variables, and $F$ contains $(abc)$ and $(abd)$ with $a,b,c,d$ distinct.
--
--   Then
--
--   $$C_F\le p^{n}.$$
--
--   Section 5.7.1 (a repeated pair), both subcases.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.18, Section 5.7.1

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem case_S1_repeated {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (h3 : ∀ e ∈ F, e.1.card = 3) (a b c d : α) (hdist : [a, b, c, d].Nodup)
    (h1 : (({a, b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({a, b, d} : Finset α), (∅ : Finset α)) ∈ F) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
