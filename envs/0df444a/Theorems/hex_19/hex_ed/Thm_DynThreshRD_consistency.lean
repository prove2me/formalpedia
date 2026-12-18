-- Prove2me | Theorems.hex_19.hex_ed.Thm_DynThreshRD_consistency
-- name    : DynThreshRD.consistency
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:22.088246+00:00
-- url     : https://prove2.me/theorems/19ed0991-6cb4-597b-93c4-cab3cd32d351
-- title:
--   Theorem 4 (corrected: kernel not identically zero on [0,1]) — consistency of the twice-discounted local linear estimator
-- statement:
--   Under Assumptions 1-5, with a positive bandwidth sequence h_n → 0 with n h_n → ∞ and, if T = ∞, γ < 1 and γ^{T_n} ≤ h_n^{1+ε} for all large n for some ε > 0, the twice-discounted local linear estimator τ̂_RD = τ̂^Y(h_n)/τ̂^A(h_n) of (11), computed from n IID trajectories observed up to T_n, converges in probability to the marginal policy effect in its identified form (9) (which equals (6) whenever (8) holds, by Theorem 3).
--
--   Differences from the source:
--   - encoding: the g-formula (3) for a horizon T with policy-independent kernels P[Z_t | S_t] and P[Y_t | S_t, Z_t, A_t]; Z_t in R ∪ {-∞}, A_t = 1{Z_t >= c} → a Model with Markov kernels kZ t, kY t for every t in ℕ (kY defined for both actions), the trajectory law law M c' of every threshold policy built from the same kernels by the Ionescu-Tulcea theorem on ℕ → Obs; Z_t is an EReal with no mass at ⊤ (⊥ = -∞), A_t a Bool; for finite T the kernels after T are an arbitrary extension on which no quantity in the statement depends; reason: one encoding for both horizons; every finite-horizon model extends, and the infinite-horizon law is the paper's T = ∞ model
--   - encoding: Q^R_{c,t}(s,z,a) and other conditional moments given (S_t = s, Z_t = z, A_t = a), and E_{π_c'}[· | S_t = s] → computed from the kernels: the time-t observation (z, a, Y_t ~ P[Y_t | s, z, a]) is imposed and π_c governs later periods (forcedLaw); E[· | S_t = s] is the Ionescu-Tulcea continuation from s (contLaw); defined at every history and at both actions; reason: under π_c the event A_t ≠ 1{Z_t >= c} is null, so the off-policy Q-value is the kernel continuation value (the paper's g-formula reading)
--   - reading: conditional on S_t and Z_t > -∞, Z_t has a density f*_t(·|S_t), continuous at c almost surely; f_t := f*_t P(Z_t > -∞ | S_t) → f t s is a density of the restriction to ℝ of P[Z_t ∈ · | S_t = s] for every period t <= T and every history s (so f_t = f*_t P(Z_t > -∞ | s), the sub-probability density), and f t (S_t) is continuous at c for almost every history under π_c; reason: the suprema over all histories s_t in (8) and the use of f_t at histories reached under other cutoffs c' require f_t(·|s) at every history; the paper writes f_t(·|s) as a function of s throughout
--   - encoding: conditions stated for all t >= 0 → conditions stated for every period t <= T (all t when T = ∞); reason: periods after a finite horizon do not exist in the source model; in the Lean model they are an irrelevant extension
--   - correction: Assumption 5 (i): the kernel K is continuous, supported on [-1, 1], and not identically zero → K continuous, nonnegative, supported on [-1, 1], and not identically zero on [0, 1]; reason: K enters only through K(|Z - c|/h); a K vanishing on [0, 1] but not on [-1, 0) (e.g. a tent supported on [-1, -1/2]) gives all weights zero, so the regression (11) is degenerate, tauhat_RD is 0/0 and kappa_j = 0 makes xi_1, xi_2 undefined, and the result fails; the proofs use kappa_0 > 0 and kappa_0 kappa_2 - kappa_1^2 > 0 (pp. 40-41); excluded cases: K with K(|u|) = 0 for all u
--   - reading: Γ^R_t inside the population conditional moments m^R_{2,t}, the cross-moments of Assumption 6 and V_GH → the full future sum ∑_{j=0}^{T-t} γ^j R_{t+j} (retFrom), with m^R_{2,t} taken in [0, ∞] (continuity at c in the topology of [0, ∞]); reason: these population quantities are not indexed by n; the proof of Lemma C.1 (p. 38) uses Γ^R_{t,∞} with Q^R_{c,t} = E[Γ^R_{t,∞} | S_t, Z_t, A_t]; the [0, ∞]-valued moment has no junk value
--   - encoding: weights K(|Z_{i,t} - c|/h) and regressors Z_{i,t} - c → weight 0 at Z_{i,t} = -∞ (kw), regressor (Z_{i,t}).toReal - c; reason: K is supported on [-1, 1], so K(∞) = 0; the regressor is multiplied by a zero weight at Z = -∞
--   - encoding: tauhat^R(h) = e_1^T argmin (11) and tau^R_n = e_1^T argmin (B.12) (the argmin need not be unique); tauhat_RD = tauhat^Y/tauhat^A → the tau-coordinate of the least-norm minimizer (selParam of minNormArgmin); the ratio uses Lean's x/0 = 0; reason: a definite selection; all minimizers share tau once the profiled matrix of Lemma C.2 is invertible, which holds for all large n (population) and with probability tending to one (sample); tauhat^A = 0 has vanishing probability
--   - encoding: n IID trajectories from P_{π_c}; →p and →d as n → ∞ → the sample space (ℕ → Obs)^n with the product law sampleLaw M c n; X_n →p x as μ_n{|X_n - x| >= ε} → 0 for every ε > 0 (outer measure on non-measurable events); →d as weak convergence of laws (Mathlib TendstoInDistribution, which includes a.e.-measurability of each statistic); N(0, v) is gaussianReal 0 v (Dirac at 0 if v = 0); reason: the laws of the statistics depend only on the law of the sample, so the canonical product space loses nothing
--   - generalization: the causal parameter tau_RD defined in (6), a ratio of cutoff derivatives → the identified ratio (9), ratio9 = gradSum Y / gradSum A, without the integrability conditions (8); reason: (6) presupposes the cutoff derivatives, which this result does not assume; the proofs target the ratio (9) (pp. 32-33, (B.13)); under (8) Theorem 3 gives (6) = (9), so the statement specializes to the source's
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Theorem 4, p. 9

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace DynThreshRD

/-- Theorem 4, Ghosh and Wager, arXiv:2512.15244v2, p. 9: under Assumptions 1-5, with
`h_n → 0`, `n h_n → ∞` and, if `T = ∞`, `γ < 1` and `γ^{T_n} ≤ h_n^{1+ε}` for all large `n`,
the twice-discounted local linear estimator `τ̂_RD` of (11) converges in probability to the
marginal policy effect, here its identified form (9) (equal to (6) under (8), Theorem 3). -/
theorem consistency (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm4Conditions M T γ c f K h Tn) :
    ConvInProb (sampleLaw M c) (fun n D => tauHatRD γ c K (h n) (Tn n) D)
      (ratio9 M T γ c f) := by sorry

end DynThreshRD
