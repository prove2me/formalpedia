-- Prove2me | Theorems.hex_07.hex_14.Thm_WatsonPseudodeterminism_MASeparation_LB_uniform_of_dense
-- name    : WatsonPseudodeterminism.MASeparation.LB.uniform_of_dense
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:29.145951+00:00
-- url     : https://prove2.me/theorems/0714dec3-07b6-418b-872c-d00627dd2da8
-- title:
--   Block-wise dense sides make $g^F$ multiplicatively uniform
-- statement:
--   Let $h=100\lceil\log_2 n\rceil$ with $n\ge 2^{10}$, let $m\le n$, and let $A,B\subseteq(\{0,1\}^h)^m$ be finite sets of block inputs. Let $F\subseteq[m]$ and suppose both $A$ and $B$ are $0.6$-dense on $F$: for every nonempty $T\subseteq F$ and every value $u$, at most $2^{-0.6h|T|}|A|$ elements of $A$ agree with $u$ on the blocks of $T$ (and likewise for $B$). Then for every $z\in\{0,1\}^m$,
--   $$\Bigl|\,\#\{(x,y)\in A\times B:\ g(x_i,y_i)=z_i\ \forall i\in F\}-\frac{|A||B|}{2^{|F|}}\Bigr|\le\frac{1}{200}\cdot\frac{|A||B|}{2^{|F|}},$$
--   where $g$ is inner product mod 2.
--
--   This is the multiplicative-uniformity property of the inner-product gadget on block-wise dense sources: it is what makes the rectangles produced by the packing lemma balanced with respect to their structure.
-- source:
--   Göös–Lovett–Meka–Watson–Zuckerman, Rectangles are nonnegative juntas, SIAM J. Comput. 45(5) 2016 (ECCC TR14-147), Lemma 13 and Corollary 14 (pp. 10-11); used for Lemma 3 of Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 submission #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf (p. 7)

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- GLMWZ16 Lemma 13 / Corollary 14 (inner-product gadget, h = 100⌈log₂ n⌉):
if both sides are 0.6-block-wise dense on the coordinates F, every pattern z on F is hit by
a (1 ± 1/200) fraction of the uniform mean. -/
theorem uniform_of_dense (n m : ℕ) (hn : 2 ^ 10 ≤ n) (hm : m ≤ n)
    (A B : Finset (BlockInput (gadgetLength n) m)) (F : Finset (Fin m))
    (hA : BlockDense 0.6 A F) (hB : BlockDense 0.6 B F) (z : Fin m → Bool) :
    |((((A ×ˢ B).filter (fun p => ∀ i ∈ F, gadget (p.1 i) (p.2 i) = z i)).card : ℕ) : ℝ) -
        ((A.card : ℝ) * B.card) / 2 ^ F.card| ≤
      (1 / 200 : ℝ) * (((A.card : ℝ) * B.card) / 2 ^ F.card) := by sorry

end WatsonPseudodeterminism.MASeparation.LB
