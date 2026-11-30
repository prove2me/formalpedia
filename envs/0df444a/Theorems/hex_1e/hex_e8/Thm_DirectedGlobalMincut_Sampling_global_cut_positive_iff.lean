-- Prove2me | Theorems.hex_1e.hex_e8.Thm_DirectedGlobalMincut_Sampling_global_cut_positive_iff
-- name    : DirectedGlobalMincut.Sampling.global_cut_positive_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:11.841309+00:00
-- url     : https://prove2.me/theorems/1ee81bea-4999-46f2-93ec-f261f00eabf6
-- title:
--   Every global cut is entered iff out- and in-arborescences rooted at $r$ exist
-- statement:
--   Positive global cuts via arborescences in both directions.
--
--   Let $G$ be a directed graph with a vertex $r$, and let $G^{\mathrm{rev}}$ be the graph obtained by reversing every arc. Then every global cut $S$ (nonempty, $S\ne V$) is entered by at least one arc of $G$ if and only if
--
--   1. $G$ has a spanning out-arborescence rooted at $r$, and
--   2. $G^{\mathrm{rev}}$ has a spanning out-arborescence rooted at $r$ (an in-arborescence of $G$).
--
--   Equivalently, $G$ is strongly connected exactly when every vertex is reachable from $r$ and $r$ is reachable from every vertex.
--
--   This is the connectivity analogue of the reduction used throughout the source: the directed global minimum cut is the smaller of the minimum rooted cuts of $G$ and $G^{\mathrm{rev}}$ for a fixed root $r$. Cuts not containing $r$ are rooted cuts of $G$, and cuts containing $r$ correspond to rooted cuts of $G^{\mathrm{rev}}$ through complementation.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 1/2: the directed global minimum cut is the smaller of the minimum rooted cut in G and in its reversal for a fixed root r; here the unweighted connectivity version: every global cut is entered iff spanning out- and in-arborescences rooted at r exist; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem global_cut_positive_iff {n m : ℕ} (G : Graph n m) (r : Fin n) :
    ((∃ T, IsTree G r T) ∧ ∃ T, IsTree (reverseGraph G) r T) ↔
      ∀ S : Finset (Fin n), IsCut S → 1 ≤ (G.enteringArcs S).card := by sorry

end DirectedGlobalMincut.Sampling
