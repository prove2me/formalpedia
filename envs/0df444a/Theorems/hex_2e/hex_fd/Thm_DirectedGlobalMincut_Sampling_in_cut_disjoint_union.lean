-- Prove2me | Theorems.hex_2e.hex_fd.Thm_DirectedGlobalMincut_Sampling_in_cut_disjoint_union
-- name    : DirectedGlobalMincut.Sampling.in_cut_disjoint_union
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:17:46.753693+00:00
-- url     : https://prove2.me/theorems/2efdf831-5fc1-552d-98fc-0d9b5827af7e
-- title:
--   $d^-(A\cup B)+w(E(A,B))+w(E(B,A))=d^-(A)+d^-(B)$ for disjoint $A,B$
-- statement:
--   In-cut weight of a disjoint union.
--
--   Let $G=(V,E)$ be a digraph with real arc weights $w$, and write $d^-(S)=w(\delta^-(S))$. For disjoint $A,B\subseteq V$,
--   $$d^-(A\cup B)+w\bigl(E(A,B)\bigr)+w\bigl(E(B,A)\bigr)=d^-(A)+d^-(B),$$
--   where $E(X,Y)$ is the set of arcs with tail in $X$ and head in $Y$.
--
--   This is the special case $A\cap B=\emptyset$ of `in_cut_submodular_identity`. For nonnegative weights it gives $d^-(A\cup B)\le d^-(A)+d^-(B)$, with equality exactly when no positive-weight arc joins $A$ and $B$. This is the situation of the pairwise disjoint minimal rooted minimum cuts in `minimal_rooted_min_cuts_disjoint`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (in-cuts delta^-(S), p. 2); in-cut weight of a disjoint union, the A ∩ B = ∅ case of the exact submodularity identity; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem in_cut_disjoint_union {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (A B : Finset (Fin n))
    (hAB : Disjoint A B) :
    cutWeight G w (A ∪ B) +
      ∑ e ∈ G.arcs.filter (fun e => (G.tail e ∈ A ∧ G.head e ∈ B) ∨
        (G.tail e ∈ B ∧ G.head e ∈ A)), w e =
      cutWeight G w A + cutWeight G w B := by sorry

end DirectedGlobalMincut.Sampling
