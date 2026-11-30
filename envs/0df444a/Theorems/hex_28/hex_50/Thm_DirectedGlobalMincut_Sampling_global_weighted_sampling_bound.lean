-- Prove2me | Theorems.hex_28.hex_50.Thm_DirectedGlobalMincut_Sampling_global_weighted_sampling_bound
-- name    : DirectedGlobalMincut.Sampling.global_weighted_sampling_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:19:19.755175+00:00
-- url     : https://prove2.me/theorems/2850cb7a-dcb2-5ee9-94b9-f175c2161776
-- title:
--   Global cuts: samplers in $G$ and $G^{\mathrm{rev}}$ with $\Pr[1\text{-respect}]\ge2-w(\delta^-(S))/L-2^{-t}(n-1)$
-- statement:
--   Sampling guarantees for every global cut, using the graph and its reverse.
--
--   Let $G=(V,E)$ be a digraph with $n$ vertices and arc weights $w\ge0$, fix a vertex $r$, and let $L>0$ be at most the global connectivity: $w(\delta^-(S))\ge L$ for every cut $S$ ($\emptyset\ne S\ne V$). Let $G^{\mathrm{rev}}$ be the reverse graph. For every $t\ge0$ there are probability distributions $\mu_1$ on spanning $r$-arborescences of $G$ and $\mu_2$ on spanning $r$-arborescences of $G^{\mathrm{rev}}$ such that every cut $S$ satisfies:
--
--   1. if $r\notin S$, then $$\Pr_{T\sim\mu_1}\big[\,|T\cap\delta^-_G(S)|=1\,\big]\ge2-\frac{w(\delta^-(S))}{L}-2^{-t}(n-1);$$
--   2. if $r\in S$, then $$\Pr_{T\sim\mu_2}\big[\,|T\cap\delta^-_{G^{\mathrm{rev}}}(V\setminus S)|=1\,\big]\ge2-\frac{w(\delta^-(S))}{L}-2^{-t}(n-1).$$
--
--   Every global cut either avoids $r$, and is then a rooted cut of $G$, or contains $r$, and then its complement is a rooted cut of $G^{\mathrm{rev}}$ entered by exactly the same arcs. Sampling once in $G$ and once in $G^{\mathrm{rev}}$ therefore covers all global cuts. This is how Theorem 1.1 obtains the global minimum cut from two rooted computations.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Sections 1-2 (p. 1-3): global minimum cut via rooted cuts in G and in the reverse graph for a fixed root r; sampling guarantee of Theorem 1.1 for every global cut; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem global_weighted_sampling_bound {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (L : ℝ) (hL : 0 < L) (hcut : ∀ S, IsCut S → L ≤ ∑ e ∈ G.enteringArcs S, w e) (t : ℕ) :
    ∃ μ₁ μ₂ : PMF (Finset (Fin m)), (∀ T ∈ μ₁.support, IsTree G r T) ∧
      (∀ T ∈ μ₂.support, IsTree (reverseGraph G) r T) ∧
      ∀ S, IsCut S →
        (r ∉ S → 2 - (∑ e ∈ G.enteringArcs S, w e) / L - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) ≤
          ∑ T, (μ₁ T).toReal * (if OneRespects G T S then 1 else 0)) ∧
        (r ∈ S → 2 - (∑ e ∈ G.enteringArcs S, w e) / L - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) ≤
          ∑ T, (μ₂ T).toReal *
            (if OneRespects (reverseGraph G) T (Finset.univ \ S) then 1 else 0)) := by sorry

end DirectedGlobalMincut.Sampling
