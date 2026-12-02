-- Prove2me | Theorems.hex_41.hex_a1.Thm_SmoothAmbEq_Gaussian_betaZ_solves_sde
-- name    : SmoothAmbEq.Gaussian.betaZ_solves_sde
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:52:39.495152+00:00
-- url     : https://prove2.me/theorems/41a17a52-9c1d-577c-87b8-622b070495e9
-- title:
--   The closed form (C.1) of β^z solves the posterior-mean SDE (5.3)
-- statement:
--   Let $W$ be a standard Brownian motion on a probability space $(\Omega,\mathcal F,P)$, let $\sigma,\sigma_0>0$ and
--   $$\zeta(s)=\frac{\sigma^2\sigma_0^2}{\sigma^2+s\sigma_0^2}.$$
--   Fix $0\le t\le T$, a hypothetical drift $z\in\mathbb R$ and an initial posterior mean $\beta\in\mathbb R$, and let $\beta^z$ be the process given explicitly by (C.1):
--   $$\beta^z_s=\zeta(s)\Big[\zeta(t)^{-1}\beta+z\sigma^{-2}(s-t)+\sigma^{-1}(W_s-W_t)\Big],\qquad s\ge t.$$
--
--   **Claim.** The Itô integral $I_v=\int_0^v\mathbf 1_{\{u\le T-t\}}\,\zeta(t+u)\sigma^{-1}\,dB_u$ of the deterministic integrand $\zeta(t+\cdot)/\sigma$ (cut off after the horizon) against the Brownian increments $B_u=W_{t+u}-W_t$ exists, and almost surely, for every $s\in[t,T]$,
--   $$\beta^z_s=\beta+\int_t^s\frac{\zeta(u)}{\sigma^2}\big(z-\beta^z_u\big)\,du+\int_t^s\frac{\zeta(u)}{\sigma}\,dW_u .$$
--
--   In other words, the closed form (C.1) is a solution of the linear SDE (5.3),
--   $$d\beta^z_s=\frac{\zeta(s)}{\sigma^2}\Big[(z-\beta^z_s)\,ds+\sigma\,dW_s\Big],\qquad \beta^z_t=\beta,$$
--   which drives the posterior mean in the inside system (5.2)–(5.3). This justifies replacing the SDE by the explicit formula (C.1) in Appendix C and in the definition of the inside system.
--
--   **Formalization Note** The Itô integral is the step-sum construction `EthierKurtz.HasBrownianItoIntegral` with respect to the filtration of the increments after $t$, and $\int_t^s$ appears as $I_{s-t}$.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, §5.1, p. 14, SDE (5.3) for β^z; Appendix C (Some Results on β^z), p. 25, explicit solution (C.1) obtained from (5.3)

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- (C.1) solves (5.3) (Appendix C, p. 25; §5.1, p. 14): the explicit process
`β^z_s = ζ(s)[ζ(t)⁻¹β + zσ⁻²(s - t) + σ⁻¹(W_s - W_t)]` satisfies, almost surely for all
`s ∈ [t, T]`, the linear SDE `dβ^z_s = ζ(s)σ⁻²[(z - β^z_s) ds + σ dW_s]`, `β^z_t = β`, in integral
form, with the stochastic integral `∫_t^s ζ(u)σ⁻¹ dW_u` an Itô integral against the Brownian
increments after `t`. -/
theorem betaZ_solves_sde (M : Model) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z t β : ℝ)
    (ht : t ∈ Icc 0 M.T) :
    ∃ I : ℝ≥0 → Ω → ℝ,
      EthierKurtz.HasBrownianItoIntegral P (shiftFiltration W t) (shiftBM W t)
        (fun v _ => if (v : ℝ) ≤ M.T - t then M.ζ (t + v) / M.σ else 0) I ∧
      ∀ᵐ ω ∂P, ∀ s ∈ Icc t M.T,
        betaZ M W z t β s ω = β + (∫ u in t..s, M.ζ u / M.σ ^ 2 * (z - betaZ M W z t β u ω))
          + I (s - t).toNNReal ω := by
  sorry

end SmoothAmbEq.Gaussian
