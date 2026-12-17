-- Prove2me | Theorems.hex_3d.hex_15.Thm_CarbonPricingTraffic_minimal_price_rational
-- name    : CarbonPricingTraffic.minimal_price_rational
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:01:30.734187+00:00
-- url     : https://prove2.me/theorems/3d150b3c-ec33-5e16-bfd4-3e59c6bf9efd
-- title:
--   Theorem 5.2 (mathematical part) — the minimal implementing price exists and is rational
-- statement:
--   Let $G=(V,E)$ be a Section 5 network with **rational** data: demands $d_i$, breakpoints $\sigma_{e,k}$, cost coefficients $a_{e,k},b_{e,k}$ and edge externalities $g_e\ge0$. Assume a single externality class, separable, piecewise affine, continuous and strictly increasing travel times, and constant externalities. Let $B\in\mathbb Q_{\ge0}$ be a feasible budget, i.e. $G(y)\le B$ for some feasible flow $y$.
--
--   **Theorem (minimal price is rational).** The set
--
--   $$
--   \Lambda_B=\{\lambda\ge0\mid\exists\,x\in WE(\lambda):\ G(x)\le B\}
--   $$
--
--   has a least element $\lambda^*$, and $\lambda^*\in\mathbb Q$.
--
--   This is the mathematical content of Theorem 5.2: the minimal price $\lambda$ with $G(x(\lambda))\le B$, which the binary search of Theorem 5.2 outputs exactly, exists and is a rational number. In the paper, rationality is implicit in the argument that $\lambda^*$ is an optimal value of the linear program (LP$_{\mathcal S}$) over the edge-state polyhedron $P(\mathcal S)$, whose basic solutions are rational by Cramer's rule.
--
--   **Formalization Note.** Rational networks are `RatNetwork`, with all data cast to reals. The statement is the second half of the formal Theorem 5.2 (`IsLeast … (q : ℝ)` for some `q : ℚ`), without the polynomial-time algorithm.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, pp. 32–33, Theorem 5.2 and its proof (λ± are optimal values of (LP_S), Cramer's rule); Lemmas 5.3–5.4, pp. 29–30

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_09.hex_ca.Def_CarbonPricingTraffic_Computation

namespace CarbonPricingTraffic

/-- **Theorem 5.2, mathematical part** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing
in Traffic Networks, arXiv:2508.09280v2, Theorem 5.2 and its proof, pp. 32–33). For a Section 5
network with rational data and a feasible rational budget `B ≥ 0`, the minimal price `λ ≥ 0` with
`G(x(λ)) ≤ B` exists and is a rational number. -/
theorem minimal_price_rational (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed)
    (hB : 0 ≤ B) (hfeas : ∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B) :
    ∃ q : ℚ, IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ D.toPANetwork.WEq hD s, D.toPANetwork.Gx x ≤ B}
      (q : ℝ) := by sorry

end CarbonPricingTraffic
