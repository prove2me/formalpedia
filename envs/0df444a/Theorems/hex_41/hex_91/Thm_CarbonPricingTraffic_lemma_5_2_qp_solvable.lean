-- Prove2me | Theorems.hex_41.hex_91.Thm_CarbonPricingTraffic_lemma_5_2_qp_solvable
-- name    : CarbonPricingTraffic.lemma_5_2_qp_solvable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:56:20.416371+00:00
-- url     : https://prove2.me/theorems/41919f72-8d04-50c8-9faf-0cbd1c1be8bb
-- title:
--   Lemma 5.2: $(\mathrm{QP}_\lambda)$ has an optimal solution, and it is a Wardrop equilibrium
-- statement:
--   Let $G=(V,E)$ be a Section 5 network with commodities $I$, demands $d_i>0$, edge travel times $\tau_e$ that are continuous, strictly increasing and piecewise affine with breakpoints $0=\sigma_{e,0}<\sigma_{e,1}<\dots<\sigma_{e,K}$ and slopes $a_{e,k}>0$, charges $g_e\ge0$, and priced costs $c^\lambda_e=\tau_e+g_e\lambda$. Fix $\lambda\ge0$ and consider the segment quadratic program
--   $$
--   (\mathrm{QP}_\lambda)\qquad\min_{x,y}\ \sum_{e\in E}\sum_{k=0}^K\Big(\frac{a_{e,k}}2y_{e,k}^2+c^\lambda_e(\sigma_{e,k})\,y_{e,k}\Big)
--   $$
--   subject to $x\in F$, $x_e=\sum_{k}y_{e,k}$ for all $e$, $0\le y_{e,k}\le\sigma_{e,k+1}-\sigma_{e,k}$ for $k<K$, and $y_{e,K}\ge0$.
--
--   **Claim.** $(\mathrm{QP}_\lambda)$ has an optimal solution $(x,y)$, and for every such solution $x\in WE(\lambda)$. In particular, a Wardrop equilibrium exists at every price $\lambda\ge0$.
--
--   This is the solvability half of Lemma 5.2: the program used to compute equilibria has an optimum, and every optimum yields an equilibrium.
--
--   **Formalization Note.** The data of the program are the definitions `qpFeasible` and `qpObj` of `Def_CarbonPricingTraffic_SegmentQP`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 5.2 and its proof, pp. 27-28 (program (QP_λ))

import Mathlib
import Definitions.hex_9b.hex_21.Def_CarbonPricingTraffic_SegmentQP

namespace CarbonPricingTraffic

/-- Lemma 5.2, existence part (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, proof of Lemma 5.2, pp. 27–28): for every price `λ ≥ 0` the
segment quadratic program `(QP_λ)` has an optimal solution, and the path flow of such a solution is
a Wardrop equilibrium `x ∈ WE(λ)`. -/
theorem lemma_5_2_qp_solvable (N : PANetwork) (hN : N.WellFormed) (t : ℝ) (ht : 0 ≤ t) :
    ∃ z ∈ N.qpFeasible hN, (∀ z' ∈ N.qpFeasible hN, N.qpObj t z.2 ≤ N.qpObj t z'.2) ∧
      z.1 ∈ N.WEq hN t := by sorry

end CarbonPricingTraffic
