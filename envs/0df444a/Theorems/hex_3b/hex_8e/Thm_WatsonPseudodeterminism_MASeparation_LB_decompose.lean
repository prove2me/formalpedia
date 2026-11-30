-- Prove2me | Theorems.hex_3b.hex_8e.Thm_WatsonPseudodeterminism_MASeparation_LB_decompose
-- name    : WatsonPseudodeterminism.MASeparation.LB.decompose
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:39.080931+00:00
-- url     : https://prove2.me/theorems/3b8e8106-10e5-5548-9151-fc56a376206a
-- title:
--   Structured decomposition of a protocol's $b$-inputs inside $R$
-- statement:
--   Let $h=100\lceil\log_2 n\rceil$, $n\ge2^{10}$, $s$ a structure of width $w$, $R\subseteq S^{a,b}$, $z$ agreeing with $c$ and $|R_z|\ge2^{-k}|S^{a,b}_z|$. Let $P$ be a deterministic protocol of depth $\le D$, $e\in\mathbb N$ and $b\in\{0,1\}$. Then there is a family $\mathcal Q$ of pairwise disjoint subrectangles of $R$ on which $P$ outputs $b$, with
--   $$\sum_{Q\in\mathcal Q}|Q_z|\ \ge\ 0.99\bigl(|\{p\in R_z:P(p)=b\}|-2^{-(e+4)}|R_z|\bigr),$$
--   and for each $Q$ a structure $s'$ extending $s$, with $z$ agreeing with $c'$, $Q$ $(a',b',c')$-balanced, $w'-w\le k+D+e+12$ and $|Q_z|\ge2^{-(k+D+e+12-(w'-w))}|S^{a',b'}_z|$.
--
--   It is obtained by partitioning $P^{-1}(b)\cap R$ into at most $2^D$ rectangles, discarding the minor ones ($|R^\ell_z|<2^{-(D+e+4)}|R_z|$) and applying Lemma 3 to the major ones.
-- source:
--   Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 submission #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf, §4 preprocessing and iterative phases (pp. 11-12): major/minor rectangles and Lemma 3

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- Decompose the b-inputs of a depth-D protocol inside a structured rectangle R
(density 2^{-k}) into balanced, structured, dense subrectangles (Lemma 3 applied to the major
protocol rectangles; minor ones lose at most 2^{-(e+4)}|R_z|). -/
theorem decompose (n : ℕ) (hn : 2 ^ 10 ≤ n) (s : GadgetStructure (gadgetLength n) n)
    (R : GadgetRectangle (gadgetLength n) n) (hR : Subrectangle R s.rectangle)
    (z : Fin n → Bool) (hz : s.Agrees z) (k : ℝ)
    (hk : (2 : ℝ) ^ (-k) * ((slice s.rectangle z).card : ℝ) ≤ ((slice R z).card : ℝ))
    (P : Protocol (BlockInput (gadgetLength n) n) (BlockInput (gadgetLength n) n))
    (D e : ℕ) (hP : P.depth ≤ D) (b : Bool) :
    ∃ qs : Finset (GadgetRectangle (gadgetLength n) n),
      (∀ Q ∈ qs, Subrectangle Q R) ∧
      (∀ Q ∈ qs, ∀ p ∈ rectPoints Q, P.eval p.1 p.2 = b) ∧
      (∀ Q ∈ qs, ∀ Q' ∈ qs, Q ≠ Q' → DisjointRectangles Q Q') ∧
      (0.99 : ℝ) * ((((slice R z).filter (fun p => P.eval p.1 p.2 = b)).card : ℝ) -
          (2 : ℝ) ^ (-((e : ℝ) + 4)) * ((slice R z).card : ℝ)) ≤ ∑ Q ∈ qs, ((slice Q z).card : ℝ) ∧
      ∀ Q ∈ qs, ∃ s' : GadgetStructure (gadgetLength n) n, Extends s s' ∧ s'.Agrees z ∧
        StructureBalanced Q s' ∧
        (s'.width : ℝ) - s.width ≤ k + D + e + 12 ∧
        (2 : ℝ) ^ (-(k + D + e + 12 - ((s'.width : ℝ) - s.width))) *
            ((slice s'.rectangle z).card : ℝ) ≤ ((slice Q z).card : ℝ) := by sorry

end WatsonPseudodeterminism.MASeparation.LB
