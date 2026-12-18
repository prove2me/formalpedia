-- Prove2me | Theorems.hex_46.hex_21.Thm_UnstructuredDemand_proxy_distance_from_lm
-- name    : UnstructuredDemand.proxy_distance_from_lm
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:18.275468+00:00
-- url     : https://prove2.me/theorems/4621048c-4dbb-5a2c-94cf-546e1990ddf8
-- title:
--   Proposition 7 — projected proxy-distance and Euclidean proxy-error bounds from LM1
-- statement:
--   Under the Case 2 standing conditions and Assumptions 3 and 4, with gammaHat = gamma(thetaHat, eTilde) as defined on p. 20, for every deterministic sequence C_n tending to infinity and every epsilon>0, wpa1 LM1 and the projected proxy error are related in both directions with the exact factors (1+epsilon)/(1+3epsilon) and (1+3epsilon)/(1+epsilon). Also wpa1, LM1<=C_n^2 implies ||sqrt(n)vec(eTilde-eStar)|| <= (1+3epsilon)C_n/sigma_min(MH^(1/2)G_e'). Here M is the printed projection and eStar is required only to represent gamma0.
--
--   Differences from the source:
--   - generalization: Fix any sequence C_n increasing to infinity → every real sequence C_n with C_n -> infinity (monotonicity is not required); reason: specializes to every nondecreasing diverging sequence; the wpa1 qualifiers depend only on divergence
--   - encoding: (d_i, p_i, y_i) are independent across individuals; k_i and sigma_i are random functions of (p_i, y_i); sigma_0=1-sum_j sigma_j and d_i0=1-sum_j d_ij → observations (obsState_i, choice_i) are i.i.d. and measurable; k_i and sigma_i are fixed measurable functionals of obsState_i; choices and probabilities are vectors over Fin (J+1) with the outside option as the last coordinate, choices one-hot and probabilities summing to one on Gamma; (23) is the conditional-mean identity given obsState_i; reason: explicit rendering of the Section 6.2 / Section 3 standing setting (pp. 18-21, 38)
--   - reading: Assumption 3(ii) bounds V_i(.)^(-1) on N without stating positivity separately → choice probabilities (outside option included) are strictly positive on N almost surely; reason: V_i = diag(sigma_i) - sigma_i sigma_i is invertible exactly when all inside and outside probabilities are positive, so Assumption 3(ii) presupposes this on N
--   - reading: theta_hat satisfies the first-order condition 0 = G_theta_hat S_hat; M H^(1/2) G_e' has full rank → the first-order condition holds at every sample size and outcome; full rank is full column rank (injectivity); reason: the source states the first-order condition without qualification; M has rank at most dim(gamma)-dim(theta), so full row rank is impossible and full column rank is the only full-rank reading, the one that makes sigma_min positive as the source notes
--   - encoding: vec(eTilde-eStar) → the proxy is its full finite coordinate vector; reason: this preserves the complete proxy domain
--   - encoding: each conclusion is qualified by wpa1 → the outer probability of the failure event tends to zero; reason: for measurable events this is probability tending to one; no measurability of the event is presupposed
-- source:
--   arXiv:2601.05374v2, Proposition 7, p. 41 (PDF 42)

import Definitions.hex_b6.hex_a0.Def_UnstructuredDemand_Case2

set_option autoImplicit false

open Filter MeasureTheory

namespace UnstructuredDemand

/-- Proposition 7, arXiv:2601.05374v2, p. 41 (PDF 42): LM1 controls the
projected proxy error in both directions and, through the smallest singular value,
the full Euclidean proxy error. -/
theorem proxy_distance_from_lm
    {Ω : Type*} [MeasurableSpace Ω] (dγ J dθ de dObs : ℕ)
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA3 : Case2Assumption3 E μ) (hA4 : Case2Assumption4 E μ) :
    ∀ C : ℕ → ℝ, Tendsto C atTop atTop → ∀ ε : ℝ, 0 < ε →
      WithProbabilityOne μ (fun n w ↦
        (1 + ε) / (1 + 3 * ε) * (Real.sqrt (case2LM1 E n w) - ε * C n) ≤
          ‖Matrix.mulVec (proxyJacobianMap E μ)
            ((Real.sqrt n) • (E.proxyHat n w - E.proxyStar))‖ ∧
        ‖Matrix.mulVec (proxyJacobianMap E μ)
            ((Real.sqrt n) • (E.proxyHat n w - E.proxyStar))‖ ≤
          (1 + 3 * ε) / (1 + ε) * (Real.sqrt (case2LM1 E n w) + ε * C n)) ∧
      WithProbabilityOne μ (fun n w ↦ case2LM1 E n w ≤ (C n) ^ 2 →
        ‖(Real.sqrt n) • (E.proxyHat n w - E.proxyStar)‖ ≤
          (1 + 3 * ε) * C n / minSingularValue (proxyJacobianMap E μ)) := by sorry

end UnstructuredDemand
