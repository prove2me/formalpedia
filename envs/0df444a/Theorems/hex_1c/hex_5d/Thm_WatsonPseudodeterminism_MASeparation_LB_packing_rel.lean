-- Prove2me | Theorems.hex_1c.hex_5d.Thm_WatsonPseudodeterminism_MASeparation_LB_packing_rel
-- name    : WatsonPseudodeterminism.MASeparation.LB.packing_rel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:35.024679+00:00
-- url     : https://prove2.me/theorems/1c5d4f7e-3f8b-531d-8942-ee8a28636aa6
-- title:
--   Lemma 3 ([GLMWZ16]) relative to a base structure
-- statement:
--   Let $h=100\lceil\log_2n\rceil$, $n\ge2^{10}$, $m\le n$, let $s=(a,b,c)$ be a structure of width $w$, $R\subseteq S^{a,b}$ a rectangle, $z\in\{0,1\}^m$ agreeing with $c$, and $k\in\mathbb R$ with $|R_z|\ge2^{-k}|S^{a,b}_z|$. Then there is a set $\mathcal Q$ of pairwise disjoint subrectangles of $R$ with $\sum_{Q\in\mathcal Q}|Q_z|\ge0.99|R_z|$, such that for each $Q\in\mathcal Q$ there is a structure $(a',b',c')$ extending $(a,b,c)$, of width $w'$ with $w'-w\le k+8$, such that $z$ agrees with $c'$, $Q$ is $(a',b',c')$-balanced, and
--   $$|Q_z|\ \ge\ 2^{-(k+8-(w'-w))}\,|S^{a',b'}_z|.$$
--
--   This is Watson's Lemma 3 in the relative form in which it is applied in §§3–4 (to the free coordinates of the current structure); the case of the empty base structure is Lemma 3 itself (for $n\ge2^{10}$).
-- source:
--   Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 submission #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf, Lemma 3 (p. 7) and its use 'applied to the projections ... to the ∗ coordinates' (pp. 9, 12); Göös–Lovett–Meka–Watson–Zuckerman, Rectangles are nonnegative juntas, SIAM J. Comput. 45(5) 2016 (ECCC TR14-147), Theorem 16

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- Lemma 3 of Watson ([GLMWZ16]) relative to a base structure s (n ≥ 2^10). -/
theorem packing_rel (n m : ℕ) (hn : 2 ^ 10 ≤ n) (hm : m ≤ n)
    (s : GadgetStructure (gadgetLength n) m) (R : GadgetRectangle (gadgetLength n) m)
    (hR : Subrectangle R s.rectangle) (z : Fin m → Bool) (hz : s.Agrees z) (k : ℝ)
    (hdensity : (2 : ℝ) ^ (-k) * ((slice s.rectangle z).card : ℝ) ≤ ((slice R z).card : ℝ)) :
    ∃ qs : Finset (GadgetRectangle (gadgetLength n) m),
      (∀ Q ∈ qs, Subrectangle Q R) ∧
      (∀ Q ∈ qs, ∀ Q' ∈ qs, Q ≠ Q' → DisjointRectangles Q Q') ∧
      (0.99 : ℝ) * ((slice R z).card : ℝ) ≤ ∑ Q ∈ qs, ((slice Q z).card : ℝ) ∧
      ∀ Q ∈ qs, ∃ s' : GadgetStructure (gadgetLength n) m, Extends s s' ∧
        ((s'.width : ℝ) - s.width ≤ k + 8) ∧ s'.Agrees z ∧ StructureBalanced Q s' ∧
        (2 : ℝ) ^ (-(k + 8 - ((s'.width : ℝ) - s.width))) * ((slice s'.rectangle z).card : ℝ) ≤
          ((slice Q z).card : ℝ) := by sorry

end WatsonPseudodeterminism.MASeparation.LB
