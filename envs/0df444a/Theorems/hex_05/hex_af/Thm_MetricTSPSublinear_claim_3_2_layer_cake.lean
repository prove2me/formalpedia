-- Prove2me | Theorems.hex_05.hex_af.Thm_MetricTSPSublinear_claim_3_2_layer_cake
-- name    : MetricTSPSublinear.claim_3_2_layer_cake
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:44:46.628052+00:00
-- url     : https://prove2.me/theorems/05af8802-7702-50ab-99e5-4b774684ed9c
-- title:
--   Claim 3.2: layer decomposition $\sum_e w_ex_e=\sum_i(w_i-w_{i-1})x(E_i)$
-- statement:
--   The layer decomposition in the proof of **Claim 3.2** of Azarmehr–Behnezhad: "let $w_1<w_2<\dots<w_N$ denote the distinct weights in the metric, let $w_0=0$ … let $E_i$ denote the edges of weight at least $w_i$. Then, it holds that: $K=\sum_ew_ex_e=\sum_i(w_i-w_{i-1})\,x(E_i)$."
--
--   **Setting.**
--
--   1. $E$ is a finite set of edges, and $x:E\to\mathbb R$ is arbitrary (an optimal Cut LP solution in the paper).
--   2. $t_0=0,t_1,\dots,t_N$ is a list of real thresholds; the distinct weights $w_i$ in the paper.
--   3. Every edge $e$ has weight $w_e=t_{k(e)}$ for an index $0\le k(e)\le N$.
--   4. $E_i=\{e: k(e)\ge i\}$ is the set of edges of weight at least $t_i$.
--
--   **Claim.**
--   $$\sum_{e\in E}w_e\,x_e=\sum_{i=1}^N(t_i-t_{i-1})\sum_{e\in E_i}x_e .$$
--
--   In Claim 3.2 this identity, combined with the cut constraints $x(\delta(S))\ge1$ summed over the components at each weight level, gives $K\ge M/2$.
--
--   **Formalization Note** The layers are indexed $i=0,\dots,N-1$ in the Lean statement, standing for the paper's $i+1$. No monotonicity of $t$ is needed for the identity.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 3, proof of Claim 3.2 (p.10)

import Mathlib

namespace MetricTSPSublinear

theorem claim_3_2_layer_cake {E : Type} [Fintype E] (N : ℕ) (t : ℕ → ℝ) (ht0 : t 0 = 0) (k : E → ℕ)
    (hk : ∀ e, k e ≤ N) (x : E → ℝ) :
    ∑ e, t (k e) * x e =
      ∑ i ∈ Finset.range N, (t (i + 1) - t i) * ∑ e ∈ Finset.univ.filter (fun e => i + 1 ≤ k e), x e := by sorry

end MetricTSPSublinear
