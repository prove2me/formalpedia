-- Prove2me | Theorems.hex_32.hex_b9.Thm_RobustOpt2009_RobustMDP_RobustDP_uncertainty_sets_convex
-- name    : RobustOpt2009.RobustMDP.RobustDP.uncertainty_sets_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:36:07.400168+00:00
-- url     : https://prove2.me/theorems/32b9b754-cce6-44e8-be57-16deca881475
-- title:
--   Entropy, likelihood and MAP uncertainty sets are convex
-- statement:
--   The entropy, likelihood and Maximum A Posteriori (with Dirichlet prior, $\alpha_j\ge1$) uncertainty models of Section 13.2 are convex sets.
--
--   Let $q\in\mathbb R^n$ be a reference vector with $q_j>0$ for all $j$, $\rho\in\mathbb R$, $K>0$, and $\alpha\in\mathbb R^n$ with $\alpha_j\ge1$ for all $j$. Then the following three sets are convex:
--
--   1. the **entropy model** (d):
--   $$
--   \Big\{p\in\Delta_n:\ \sum_jp_j\ln\frac{p_j}{q_j}\le\rho\Big\};
--   $$
--   2. the **likelihood model** (13.2.1):
--   $$
--   \Big\{p\in\Delta_n,\ p>0:\ \sum_jq_j\ln\frac{q_j}{p_j}\le\rho\Big\};
--   $$
--   3. the **MAP model** with Dirichlet prior density $g_{\mathrm{prior}}(p)=K\prod_jp_j^{\alpha_j-1}$:
--   $$
--   \Big\{p\in\Delta_n,\ p>0:\ \sum_jq_j\ln\frac{q_j}{p_j}-\ln g_{\mathrm{prior}}(p)\le\rho\Big\}.
--   $$
--
--   The tractability discussion of Section 13.3.1 assumes the uncertainty sets $\mathcal P^a_{ti}$ are computationally tractable convex sets. This statement verifies convexity for the information-theoretic models: they are sublevel sets of convex functions of $p$ (the map $x\mapsto x\ln x$ is convex on $[0,\infty)$, $-\ln$ is convex on $(0,\infty)$, and the prior contributes $-(\alpha_j-1)\ln p_j$ with nonnegative coefficients), intersected with the convex simplex.
--
--   **Formalization Note** In the entropy model, Lean's convention $\ln 0=0$ gives the standard $0\ln 0=0$. The likelihood and MAP models carry the positivity constraint $p>0$ explicitly, and $p_j^{\alpha_j-1}$ is the real power.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty models (c) likelihood (13.2.1) and MAP with Dirichlet prior, (d) entropy, pp. 347-348; Section 13.3.1 'Tractability Issues' (sets assumed tractable convex), p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem uncertainty_sets_convex {n : ℕ} (q : Fin n → ℝ) (hqpos : ∀ j, 0 < q j) (ρ K : ℝ)
    (hK : 0 < K) (α : Fin n → ℝ) (hα : ∀ j, 1 ≤ α j) :
    Convex ℝ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧
      ∑ j, p j * Real.log (p j / q j) ≤ ρ} ∧
    Convex ℝ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
      ∑ j, q j * Real.log (q j / p j) ≤ ρ} ∧
    Convex ℝ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
      ∑ j, q j * Real.log (q j / p j) - Real.log (K * ∏ j, p j ^ (α j - 1)) ≤ ρ} := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
