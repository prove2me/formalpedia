-- Prove2me | Theorems.hex_24.hex_a9.Thm_DirectedGlobalMincut_Sampling_global_weighted_amplified_bound
-- name    : DirectedGlobalMincut.Sampling.global_weighted_amplified_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:27:10.95154+00:00
-- url     : https://prove2.me/theorems/24a9f34b-353b-57e7-ad46-4e3dedcb2166
-- title:
--   Global cuts: $R$ samples from $G$ / $G^{\mathrm{rev}}$ miss $S$ w.p. $\le(w(\delta^-(S))/L+2^{-t}(n-1)-1)^R$
-- statement:
--   Amplified sampling guarantee for every global cut.
--
--   Let $G=(V,E)$ be a digraph with $n$ vertices and arc weights $w\ge0$, fix a vertex $r$, and let $L>0$ satisfy $w(\delta^-(S))\ge L$ for every cut $\emptyset\ne S\ne V$. For all $t,R\ge0$ there are distributions $\mu_1$ on spanning $r$-arborescences of $G$ and $\mu_2$ on spanning $r$-arborescences of the reverse graph $G^{\mathrm{rev}}$ with the following property. Draw $R$ independent samples from $\mu_1$, or from $\mu_2$, and put
--   $$\beta_S=\frac{w(\delta^-(S))}{L}+2^{-t}(n-1)-1 .$$
--   Then every cut $S$ satisfies:
--
--   1. if $r\notin S$, the probability that no sample from $\mu_1$ $1$-respects $S$ is at most $\beta_S^R$;
--   2. if $r\in S$, the probability that no sample from $\mu_2$ $1$-respects $V\setminus S$ in $G^{\mathrm{rev}}$ is at most $\beta_S^R$.
--
--   For a global minimum cut, with $L\le\lambda<4L/3$ and $2^t\ge16n$, we have $\beta_S<1/2$. So $O(\log n)$ samples from each of the two samplers recover a global minimum cut with high probability, as in the global part of Theorem 1.1.
--
--   **Formalization Note** $R$ independent samples are encoded as tuples $x:\mathrm{Fin}\,R\to$ arc sets with product weight $\prod_i\mu(x_i)$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Sections 1-2 (p. 1-3): global minimum cut via G and its reverse; 'Repeat the above independently O(log n) times'; explicit failure probability for every global cut; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem global_weighted_amplified_bound {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (L : ℝ) (hL : 0 < L) (hcut : ∀ S, IsCut S → L ≤ ∑ e ∈ G.enteringArcs S, w e) (t R : ℕ) :
    ∃ μ₁ μ₂ : PMF (Finset (Fin m)), (∀ T ∈ μ₁.support, IsTree G r T) ∧
      (∀ T ∈ μ₂.support, IsTree (reverseGraph G) r T) ∧
      ∀ S, IsCut S →
        (r ∉ S → ∑ x : Fin R → Finset (Fin m), (∏ i, (μ₁ (x i)).toReal) *
            (if ∀ i, ¬ OneRespects G (x i) S then 1 else 0) ≤
          ((∑ e ∈ G.enteringArcs S, w e) / L + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) - 1) ^ R) ∧
        (r ∈ S → ∑ x : Fin R → Finset (Fin m), (∏ i, (μ₂ (x i)).toReal) *
            (if ∀ i, ¬ OneRespects (reverseGraph G) (x i) (Finset.univ \ S) then 1 else 0) ≤
          ((∑ e ∈ G.enteringArcs S, w e) / L + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) - 1) ^ R) := by sorry

end DirectedGlobalMincut.Sampling
