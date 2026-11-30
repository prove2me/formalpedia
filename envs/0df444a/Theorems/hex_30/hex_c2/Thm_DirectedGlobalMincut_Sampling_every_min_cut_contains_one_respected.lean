-- Prove2me | Theorems.hex_30.hex_c2.Thm_DirectedGlobalMincut_Sampling_every_min_cut_contains_one_respected
-- name    : DirectedGlobalMincut.Sampling.every_min_cut_contains_one_respected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:16.167764+00:00
-- url     : https://prove2.me/theorems/30c2927d-48ea-5819-ac09-d77b4c395f8e
-- title:
--   One arborescence 1-respects a rooted min cut below every rooted min cut
-- statement:
--   Some spanning arborescence 1-respects a rooted minimum cut inside every rooted minimum cut.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$ and nonnegative arc weights $w$. Let $\lambda>0$ satisfy $w(\delta^-(S))\ge\lambda$ for every rooted cut $S$, with equality for rooted minimum cuts. Then there is a spanning $r$-arborescence $T$ such that every rooted minimum cut $S$ contains a rooted minimum cut $S'\subseteq S$ with
--   $$|T\cap\delta^-(S')|=1 .$$
--
--   A single arborescence thus serves the whole lattice of rooted minimum cuts. Below any rooted minimum cut there is one that Theorem 2.1 (cut recovery) can find from $T$. This is the existence form of the sampling step of Theorem 1.1. It combines `simultaneous_one_respecting_arborescence`, which gives an arborescence 1-respecting all inclusion-minimal rooted minimum cuts, with the fact that every rooted minimum cut contains a minimal one (take one of smallest cardinality).
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3: sampled arborescence 1-respects a rooted minimum cut, then Theorem 2.1 recovers it); existence form via the exact guess q = w/lambda and minimal rooted minimum cuts; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem every_min_cut_contains_one_respected {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∀ S, IsRootedMinimum G w r S → ∑ e ∈ G.enteringArcs S, w e = lam) :
    ∃ T, IsTree G r T ∧ ∀ S, IsRootedMinimum G w r S →
      ∃ S' ⊆ S, IsRootedMinimum G w r S' ∧ OneRespects G T S' := by sorry

end DirectedGlobalMincut.Sampling
