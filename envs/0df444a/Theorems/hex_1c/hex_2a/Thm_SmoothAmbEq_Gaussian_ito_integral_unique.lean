-- Prove2me | Theorems.hex_1c.hex_2a.Thm_SmoothAmbEq_Gaussian_ito_integral_unique
-- name    : SmoothAmbEq.Gaussian.ito_integral_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:54:19.705547+00:00
-- url     : https://prove2.me/theorems/1c2a37e3-994b-5a68-96b0-3c7c1827eb6c
-- title:
--   Uniqueness of the Itô integral against shifted Brownian motion
-- statement:
--   Let $W$ be a standard Brownian motion on a probability space $(\Omega,\mathcal F,P)$, fix $t_0\ge 0$, and let $W'_v=W_{t_0+v}-W_{t_0}$ be the Brownian increments after $t_0$, with natural filtration $(\mathcal F'_v)_{v\ge0}$. Let $H:[0,\infty)\times\Omega\to\mathbb R$ be an integrand such that, for almost every path $\omega$, $u\mapsto H_u(\omega)$ is Lebesgue measurable.
--
--   Suppose $J$ and $J'$ are both Itô integrals of $H$ against $W'$ in the step-approximation sense of Ethier and Kurtz (Chapter 5, Section 2): for every $v$ there are bounded, left-endpoint adapted step integrands on the dyadic partition of $[0,v]$ whose integrated squared distance to $H$ tends to $0$ in probability, and whose Itô sums $\sum_k a_k\,(W'_{t_{k+1}}-W'_{t_k})$ tend in probability to $J_v$ (respectively $J'_v$). Then for every $v\ge 0$,
--
--   $$J_v = J'_v \quad P\text{-almost surely.}$$
--
--   This is the well-definedness of the stochastic integral: the limit does not depend on the chosen approximating step integrands. It is used to show that the wealth equation (5.2) of Guan, Liang and Xia has at most one strong solution (condition (i) of Definition 5.1).
--
--   **Formalization Note** The integrand is indexed by elapsed time in $\mathbb R_{\ge0}$ and read at `u.toNNReal`; the measurability hypothesis is needed because the definition only asks for square-integrability of $H$, and a Bochner integral of a non-measurable function is $0$ in Lean.
-- source:
--   Ethier and Kurtz, Markov Processes: Characterization and Convergence (1986), Ch. 5, Sec. 2, pp. 279-283 (definition of the stochastic integral by step approximation); used in Guan, Liang, Xia, arXiv:2302.08181v1, Definition 5.1(i), p. 15 and Appendix G, p. 39

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Uniqueness of the Itô integral against the Brownian increments after `t₀`: two processes
`J`, `J'` that both satisfy `EthierKurtz.HasBrownianItoIntegral` for the same integrand `H`
(with `u ↦ H u ω` a.e.-measurable for a.e. path) agree almost surely at every time `v`. -/
theorem ito_integral_unique {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (t₀ : ℝ)
    (H J J' : ℝ≥0 → Ω → ℝ)
    (hHm : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun u : ℝ => H u.toNNReal ω) volume)
    (hJ : EthierKurtz.HasBrownianItoIntegral P (shiftFiltration W t₀) (shiftBM W t₀) H J)
    (hJ' : EthierKurtz.HasBrownianItoIntegral P (shiftFiltration W t₀) (shiftBM W t₀) H J')
    (v : ℝ≥0) : J v =ᵐ[P] J' v := by sorry

end SmoothAmbEq.Gaussian
