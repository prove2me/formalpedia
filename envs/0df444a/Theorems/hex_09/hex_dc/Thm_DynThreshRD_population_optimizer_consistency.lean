-- Prove2me | Theorems.hex_09.hex_dc.Thm_DynThreshRD_population_optimizer_consistency
-- name    : DynThreshRD.population_optimizer_consistency
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:40.042786+00:00
-- url     : https://prove2.me/theorems/09dcd20e-5c6a-5a6b-bd9f-f4abae0992c6
-- title:
--   Lemma C.3 (corrected: (B.13) normalisation; kernel not identically zero on [0,1]) — consistency of the population optimizers
-- statement:
--   Under the conditions of Theorem 4, the population optimizers τ^R_n of (B.12) converge, as n → ∞, to τ^R = Δμ_R(c) = E[∑_t γ^t (Q^R_{c,t}(S_t,c,1) - Q^R_{c,t}(S_t,c,0)) f_t(c|S_t)] / E[∑_t γ^t f_t(c|S_t)], for R ∈ {Y, A}.
--
--   Differences from the source:
--   - encoding: the g-formula (3) for a horizon T with policy-independent kernels P[Z_t | S_t] and P[Y_t | S_t, Z_t, A_t]; Z_t in R ∪ {-∞}, A_t = 1{Z_t >= c} → a Model with Markov kernels kZ t, kY t for every t in ℕ (kY defined for both actions), the trajectory law law M c' of every threshold policy built from the same kernels by the Ionescu-Tulcea theorem on ℕ → Obs; Z_t is an EReal with no mass at ⊤ (⊥ = -∞), A_t a Bool; for finite T the kernels after T are an arbitrary extension on which no quantity in the statement depends; reason: one encoding for both horizons; every finite-horizon model extends, and the infinite-horizon law is the paper's T = ∞ model
--   - encoding: Q^R_{c,t}(s,z,a) and other conditional moments given (S_t = s, Z_t = z, A_t = a), and E_{π_c'}[· | S_t = s] → computed from the kernels: the time-t observation (z, a, Y_t ~ P[Y_t | s, z, a]) is imposed and π_c governs later periods (forcedLaw); E[· | S_t = s] is the Ionescu-Tulcea continuation from s (contLaw); defined at every history and at both actions; reason: under π_c the event A_t ≠ 1{Z_t >= c} is null, so the off-policy Q-value is the kernel continuation value (the paper's g-formula reading)
--   - reading: conditional on S_t and Z_t > -∞, Z_t has a density f*_t(·|S_t), continuous at c almost surely; f_t := f*_t P(Z_t > -∞ | S_t) → f t s is a density of the restriction to ℝ of P[Z_t ∈ · | S_t = s] for every period t <= T and every history s (so f_t = f*_t P(Z_t > -∞ | s), the sub-probability density), and f t (S_t) is continuous at c for almost every history under π_c; reason: the suprema over all histories s_t in (8) and the use of f_t at histories reached under other cutoffs c' require f_t(·|s) at every history; the paper writes f_t(·|s) as a function of s throughout
--   - encoding: conditions stated for all t >= 0 → conditions stated for every period t <= T (all t when T = ∞); reason: periods after a finite horizon do not exist in the source model; in the Lean model they are an irrelevant extension
--   - correction: Assumption 5 (i): the kernel K is continuous, supported on [-1, 1], and not identically zero → K continuous, nonnegative, supported on [-1, 1], and not identically zero on [0, 1]; reason: K enters only through K(|Z - c|/h); a K vanishing on [0, 1] but not on [-1, 0) (e.g. a tent supported on [-1, -1/2]) gives all weights zero, so the regression (11) is degenerate, tauhat_RD is 0/0 and kappa_j = 0 makes xi_1, xi_2 undefined, and the result fails; the proofs use kappa_0 > 0 and kappa_0 kappa_2 - kappa_1^2 > 0 (pp. 40-41); excluded cases: K with K(|u|) = 0 for all u
--   - reading: Γ^R_t inside the population conditional moments m^R_{2,t}, the cross-moments of Assumption 6 and V_GH → the full future sum ∑_{j=0}^{T-t} γ^j R_{t+j} (retFrom), with m^R_{2,t} taken in [0, ∞] (continuity at c in the topology of [0, ∞]); reason: these population quantities are not indexed by n; the proof of Lemma C.1 (p. 38) uses Γ^R_{t,∞} with Q^R_{c,t} = E[Γ^R_{t,∞} | S_t, Z_t, A_t]; the [0, ∞]-valued moment has no junk value
--   - encoding: weights K(|Z_{i,t} - c|/h) and regressors Z_{i,t} - c → weight 0 at Z_{i,t} = -∞ (kw), regressor (Z_{i,t}).toReal - c; reason: K is supported on [-1, 1], so K(∞) = 0; the regressor is multiplied by a zero weight at Z = -∞
--   - correction: (B.13): tau^R := -(∂/∂c) V^R(π_c) = E[∑_t γ^t (Q^R_{c,t}(S_t,c,1) - Q^R_{c,t}(S_t,c,0)) f_t(c|S_t)] / E[∑_t γ^t f_t(c|S_t)] → tau^R := Δmu_R(c), the printed ratio (tauR = dmu R c); reason: by Theorem 3, -(∂/∂c) V^R(π_c) is the numerator alone, so the first equality is off by the factor F(c) = E[∑_t γ^t f_t(c|S_t)]; Lemma C.3 and the proof of Theorem 5 (p. 33, tau^R = Δmu_R(c)) use the ratio; excluded cases: none
--   - encoding: tauhat^R(h) = e_1^T argmin (11) and tau^R_n = e_1^T argmin (B.12) (the argmin need not be unique); tauhat_RD = tauhat^Y/tauhat^A → the tau-coordinate of the least-norm minimizer (selParam of minNormArgmin); the ratio uses Lean's x/0 = 0; reason: a definite selection; all minimizers share tau once the profiled matrix of Lemma C.2 is invertible, which holds for all large n (population) and with probability tending to one (sample); tauhat^A = 0 has vanishing probability
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Lemma C.3, p. 40

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace DynThreshRD

/-- Lemma C.3, Ghosh and Wager, arXiv:2512.15244v2, pp. 40-41 (corrected normalisation of
(B.13)): under the conditions of Theorem 4 the population optimizers `τ^R_n` of (B.12) converge
to `τ^R = Δμ_R(c) = E[∑_t γ^t (Q^R_{c,t}(S_t,c,1) - Q^R_{c,t}(S_t,c,0)) f_t(c|S_t)] /
E[∑_t γ^t f_t(c|S_t)]`. -/
theorem population_optimizer_consistency (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm4Conditions M T γ c f K h Tn) (R : Resp) :
    Tendsto (fun n => popTau M γ c K (h n) (Tn n) R) atTop (𝓝 (tauR M T γ c f R)) := by sorry

end DynThreshRD
