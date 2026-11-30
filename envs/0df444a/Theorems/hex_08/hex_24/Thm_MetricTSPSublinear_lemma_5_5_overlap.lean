-- Prove2me | Theorems.hex_08.hex_24.Thm_MetricTSPSublinear_lemma_5_5_overlap
-- name    : MetricTSPSublinear.lemma_5_5_overlap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:01:14.485608+00:00
-- url     : https://prove2.me/theorems/08249957-770e-5b15-a57c-d763e6456e73
-- title:
--   Lemma 5.5: $w(B_0)\le\sum_e w(P_e)-w(C)$ for multiply covered segments
-- statement:
--   The overlap bound in the proof of **Lemma 5.5** (Core Alignment) of Azarmehr–Behnezhad: "for each $e=(u,v)\in T\langle S\rangle$, consider the path from $q_u$ to $q_v$ in $C$, denoted by $P_e$. Since $T\langle S\rangle$ spans $S$ and the leaves of $C$ are members of $S$, the union of these paths covers $C$. ... Let $B_0$ consist of all segments covered by more than one path. Then, it holds that $w(B_0)\le\big(\sum_{e\in T\langle S\rangle}w(P_e)\big)-w(C)$."
--
--   **Setting.**
--
--   1. The core $C$ is subdivided into finitely many segments $s$ with lengths $w(s)\ge0$, so that $w(C)=\sum_s w(s)$.
--   2. $(P_e)_{e\in I}$ is a finite family of segment sets (the paths $P_e$, $e\in T\langle S\rangle$) that covers every segment. For a segment $s$, let $m(s)=\#\{e\in I:s\in P_e\}$ be its multiplicity.
--   3. $B_0=\{s:m(s)\ge2\}$ is the set of segments covered more than once.
--
--   **Claim.**
--   $$w(B_0)=\sum_{s\in B_0}w(s)\;\le\;\sum_{e\in I}w(P_e)-w(C).$$
--
--   Combined with (7), $w(P_e)\le w_T(e)$, and Lemma 4.4, this gives $w(B_0)\le w(T\langle S\rangle)-K(S)\le 2D$.
--
--   **Formalization Note** Continuous segments are discretized by subdividing $C$ at the endpoints of all paths, so that each piece is either inside or outside each $P_e$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 5.3, proof of Lemma 5.5, bound on w(B0) (pp.19-20)

import Mathlib

namespace MetricTSPSublinear

theorem lemma_5_5_overlap {Seg ι : Type} [Fintype Seg] [DecidableEq Seg] [DecidableEq ι]
    (w : Seg → ℝ) (hw : ∀ s, 0 ≤ w s) (I : Finset ι) (P : ι → Finset Seg)
    (hcover : ∀ s, ∃ e ∈ I, s ∈ P e) :
    ∑ s ∈ Finset.univ.filter (fun s => 2 ≤ (I.filter (fun e => s ∈ P e)).card), w s ≤
      ∑ e ∈ I, ∑ s ∈ P e, w s - ∑ s, w s := by sorry

end MetricTSPSublinear
