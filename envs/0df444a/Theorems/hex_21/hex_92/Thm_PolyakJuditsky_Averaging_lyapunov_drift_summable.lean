-- Prove2me | Theorems.hex_21.hex_92.Thm_PolyakJuditsky_Averaging_lyapunov_drift_summable
-- name    : PolyakJuditsky.Averaging.lyapunov_drift_summable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:18.169621+00:00
-- url     : https://prove2.me/theorems/2192c40f-3f81-541d-bd63-fb0b177fba8a
-- title:
--   Summability of the Lyapunov drift $\sum_t\gamma_{t+1}\nabla V(\Delta_t)^TR(x_t)<\infty$ a.s.
-- statement:
--   Assume the hypotheses of Theorem 2 (p. 841) in the corrected form of the mission definitions: $R:\mathbb R^N\to\mathbb R^N$ is continuous, $V$ is a Lyapunov function as in Assumption 3.1, $R$ is linearizable at $x^*$ with matrix $G$ and exponent $\lambda$ (Assumption 3.2), the noise $\xi_t=\xi_t(0)+\zeta_t$ satisfies Assumption 3.3 and the steps $\gamma_t$ satisfy Assumption 3.4. Let $x_t$ be the iterate of algorithm (7), $x_t=x_{t-1}-\gamma_t(R(x_{t-1})+\xi_t)$, $x_0$ nonrandom, and $\Delta_t=x_t-x^*$.
--
--   Then almost surely
--
--   $$\sum_{t\ge0}\gamma_{t+1}\,\nabla V(\Delta_t)^T R(x_t)<\infty .$$
--
--   This is the second conclusion of the Robbins–Siegmund almost-supermartingale theorem applied to $V(\Delta_t)$ in Part 1 of the proof of Theorem 2 (p. 849); together with $V(\Delta_t)\to V(\omega)$ it gives almost sure convergence of $x_t$ (p. 850). Every term is nonnegative by Assumption 3.1.
-- source:
--   B. T. Polyak, A. B. Juditsky, Acceleration of stochastic approximation by averaging, SIAM J. Control Optim. 30(4) (1992) 838-855, https://doi.org/10.1137/0330046, proof of Theorem 2, Parts 1-2, pp. 849-850

import Mathlib
import Definitions.hex_33.hex_28.Def_PolyakJuditsky_Averaging_Model
import Definitions.hex_c5.hex_70.Def_PolyakJuditsky_Averaging_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
namespace PolyakJuditsky.Averaging

theorem lyapunov_drift_summable {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ ξ0 : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (G S : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (hR : Continuous R) (h31 : LyapunovAssumption R xstar V)
    (h32 : LinearizationAssumption R xstar G lam)
    (h33 : NoiseAssumption P ℱ x₀ γ R ξ ξ0 xstar S) (h34 : StepAssumption γ lam) :
    ∀ᵐ ω ∂P, Summable (fun t : ℕ => γ (t + 1) *
      inner ℝ (gradient V (saIterate x₀ γ R ξ t ω - xstar)) (R (saIterate x₀ γ R ξ t ω))) := by sorry

end PolyakJuditsky.Averaging
