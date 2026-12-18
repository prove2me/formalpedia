-- Prove2me | Theorems.hex_0a.hex_65.Thm_ProperEqExtensive_L56_almost_fp_near_limit
-- name    : ProperEqExtensive.L56.almost_fp_near_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:35:53.698628+00:00
-- url     : https://prove2.me/theorems/0a65d049-982f-53d8-8d3f-49c3b330c070
-- title:
--   Almost fixed points of $F_\varepsilon$ are near limit fixed points (qualitative Lemma 5.6)
-- statement:
--   Let $K\subseteq\mathbb R^d$ be compact and let $(F_\varepsilon)_{\varepsilon>0}$ be a family of maps $K\to\mathbb R^d$, each continuous on $K$. Call $a$ a *limit fixed point* if there are $\varepsilon_k\to0^+$ and fixed points $y_k\in K$ of $F_{\varepsilon_k}$ with $y_k\to a$.
--
--   Then for every $\delta>0$ there is $\varepsilon_0>0$ such that for every $\varepsilon\in(0,\varepsilon_0]$ there is $\varepsilon'>0$ with the following property. Every $\varepsilon'$-almost fixed point of $F_\varepsilon$, i.e. every $x\in K$ with
--
--   $$\|F_\varepsilon(x)-x\|\le\varepsilon',$$
--
--   lies within distance $\delta$ of some limit fixed point $a$.
--
--   This is the qualitative content of Lemma 5.6 of the source. Almost fixed points of the perturbed circuit, for small perturbation and fine enough approximation, are close to limit points of exact fixed points as $\varepsilon\to0^+$. The source's Lemma 5.6 additionally gives explicit bounds $\varepsilon,\varepsilon'\ge\delta^{2^{O(d^3|G|)}}$ for arithmetic circuits; those explicit bounds are what $\mathrm{FIXP}_a$ membership needs.
--
--   **Formalization Note** Distances use Mathlib's sup metric on `Fin d → ℝ`; no continuity in $\varepsilon$ is assumed.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.6, p. 15 (qualitative form, without the explicit ETR bounds); cf. Etessami et al. 2014, Lemma 4.

import Mathlib

open Filter Topology

namespace ProperEqExtensive.L56

theorem almost_fp_near_limit {d : ℕ} (K : Set (Fin d → ℝ)) (hK : IsCompact K) (F : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (hF : ∀ ε : ℝ, 0 < ε → ContinuousOn (F ε) K) (δ : ℝ) (hδ : 0 < δ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ ε' : ℝ, 0 < ε' ∧ ∀ x ∈ K, dist (F ε x) x ≤ ε' → ∃ a : Fin d → ℝ, (∃ (e : ℕ → ℝ) (y : ℕ → Fin d → ℝ), (∀ k, 0 < e k) ∧ Tendsto e atTop (𝓝 0) ∧ (∀ k, y k ∈ K ∧ F (e k) (y k) = y k) ∧ Tendsto y atTop (𝓝 a)) ∧ dist x a ≤ δ := by sorry

end ProperEqExtensive.L56
