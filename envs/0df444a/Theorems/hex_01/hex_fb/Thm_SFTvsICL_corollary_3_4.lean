-- Prove2me | Theorems.hex_01.hex_fb.Thm_SFTvsICL_corollary_3_4
-- name    : SFTvsICL.corollary_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:40.951291+00:00
-- url     : https://prove2.me/theorems/01fb4797-144a-530f-9d81-4744013c0da6
-- title:
--   Corollary 3.4 — ICL weakly dominates pretraining, strictly in the non-degenerate case
-- statement:
--   Under Assumptions 3.1 and 3.2 (with $\tilde\sigma>0$), the errors (2.5) satisfy $E_{\rm ICL}\le E_{\rm pre}$. The inequality is strict when $\sigma+c>0$ and $s_i>0$ for some $i\in[r]$.
--
--   Differences from the source:
--   - reading: personalization noise ε̃_i ~ N(0, σ̃²) of (2.3) → σ̃ > 0; reason: the SFT loss (2.4) divides by σ̃², and the ICL inverse (X̃Σ_preX̃ᵀ + σ̃²I)⁻¹ needs σ̃ > 0 when X̃Σ_preX̃ᵀ is singular; the paper uses the noisy model throughout
--   - encoding: σ (noise standard deviation) and c with ‖x_i‖²_{Σθ} = c² (Assumption 3.2) → 0 ≤ σ and 0 ≤ c; reason: a standard deviation and a norm are nonnegative; only σ², c² and the sign condition σ + c > 0 enter
--   - encoding: task prior θ_i ~ N(μθ, Σθ) (p. 5) → Σθ positive semidefinite; the law is multivariateGaussian μθ Σθ; reason: a covariance matrix is positive semidefinite (Mathlib's multivariateGaussian is a Dirac mass otherwise)
--   - encoding: E_a = E‖θ* − θ̂_a‖² (2.5), expectation over θ* and the estimator (θ_pre is random: the proofs use Cov(θ_pre) = Σ_pre, pp. 41–43) → a lower Lebesgue integral in ℝ≥0∞ under the product law of θ_i ~ N(μθ, Σθ), ε_i ~ N(0, σ²), θ* ~ N(0, Σ*), ε̃_i ~ N(0, σ̃²) and the estimator noise N(0, Σ_a), all independent (sampleLaw, mse); reason: the integrand is nonnegative, so the lower integral is the expectation and has no junk value; independence of all sources is the model of Section 2.1
--   - encoding: Moore–Penrose pseudoinverse (·)†; indices i ∈ [d], i ∈ [r] → pinv defined by the four Penrose equations; i : Fin d stands for i + 1, so 'i ≤ r' is (i : ℕ) < r; reason: the Penrose equations determine A† uniquely; index shift only
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Corollary 3.4, p. 13

import Mathlib
import Definitions.hex_da.hex_aa.Def_SFTvsICL_Stat

namespace SFTvsICL

open Matrix MeasureTheory
open scoped ENNReal

/-- **Corollary 3.4** (arXiv:2607.14371v1, p. 13). Under Assumptions 3.1 and 3.2, ICL weakly
dominates pretraining, `E_ICL ≤ E_pre`, strictly when `σ + c > 0` and `s_i > 0` for some `i ∈ [r]`
(errors (2.5) of the model). -/
theorem corollary_3_4 {N Nt d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (Xt : Matrix (Fin Nt) (Fin d) ℝ) (μθ : Vec d) (Sth Sstar V : Matrix (Fin d) (Fin d) ℝ)
    (sig c sigt : ℝ) (pv s τ : Fin d → ℝ) (hSth : Sth.PosSemidef) (hsig : 0 ≤ sig) (hc : 0 ≤ c)
    (hsigt : 0 < sigt) (h31 : Assumption31 X Xt Sstar V r pv s τ) (h32 : Assumption32 X Sth c) :
    errICL X Xt μθ Sth sig Sstar sigt ≤ errPre Nt X μθ Sth sig Sstar sigt ∧
      ((0 < sig + c ∧ ∃ i : Fin d, (i : ℕ) < r ∧ 0 < s i) →
        errICL X Xt μθ Sth sig Sstar sigt < errPre Nt X μθ Sth sig Sstar sigt) := by sorry

end SFTvsICL
