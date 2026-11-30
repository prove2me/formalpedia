-- Prove2me | Theorems.hex_03.hex_b4.Thm_DirectedGlobalMincut_Sampling_disjoint_cuts_weight_packing
-- name    : DirectedGlobalMincut.Sampling.disjoint_cuts_weight_packing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:18:17.583128+00:00
-- url     : https://prove2.me/theorems/03b4995c-6e93-5f1f-b985-fbe0ab9e69a6
-- title:
--   Disjoint sets: $\sum_S w(\delta^-(S))\le w(E)$; hence $|\mathcal M|\lambda\le w(E)$
-- statement:
--   In-weights of pairwise disjoint vertex sets add up to at most the total weight. In particular, the minimal rooted minimum cuts satisfy $|\mathcal M|\,\lambda\le w(E)$.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with nonnegative arc weights $w$ and root $r$.
--
--   1. If $\mathcal F$ is a family of pairwise disjoint vertex sets, then
--   $$\sum_{S\in\mathcal F}w(\delta^-(S))\le w(E).$$
--   2. Let $\lambda$ be the common weight of all rooted minimum cuts, and $\mathcal M$ the family of inclusion-minimal rooted minimum cuts. Then
--   $$|\mathcal M|\cdot\lambda\le w(E).$$
--
--   An arc entering $S$ has its head in $S$, so an arc enters at most one set of a disjoint family. Part 2 applies part 1 to $\mathcal M$, which is pairwise disjoint by `minimal_rooted_min_cuts_disjoint`. It is the weighted analogue of `minimal_cuts_crossing_budget` and complements the averaging bound $\lambda(n-1)\le w(E)$ of `rooted_cut_average_bound`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (rooted minimum cuts and their in-weights w(delta^-(S)), p. 2); packing bound for pairwise disjoint vertex sets applied to the inclusion-minimal rooted minimum cuts; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem disjoint_cuts_weight_packing {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) :
    (∀ F : Finset (Finset (Fin n)), (∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → Disjoint S₁ S₂) →
      ∑ S ∈ F, ∑ e ∈ G.enteringArcs S, w e ≤ ∑ e, w e) ∧
    ∀ lam : ℝ, (∀ S, IsRootedMinimum G w r S → ∑ e ∈ G.enteringArcs S, w e = lam) →
      ((Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
        ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S)).card : ℝ) * lam ≤ ∑ e, w e := by sorry

end DirectedGlobalMincut.Sampling
