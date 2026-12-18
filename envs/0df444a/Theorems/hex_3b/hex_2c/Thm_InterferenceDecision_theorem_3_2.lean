-- Prove2me | Theorems.hex_3b.hex_2c.Thm_InterferenceDecision_theorem_3_2
-- name    : InterferenceDecision.theorem_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:25.834881+00:00
-- url     : https://prove2.me/theorems/3b2c4e7f-9484-5a43-b559-cc030c2c0a15
-- title:
--   Theorem 3.2 — platform: N·V̂ar_N →p V(1)/a + V(0)/(1−a) (corrected: ρ and π sum over k = 0, …, K)
-- statement:
--   For the platform under the standing assumptions, suppose $0<a<1$. Then, from any initial distribution, $N\,\widehat{Var}_N\to_p\frac1aV(1)+\frac1{1-a}V(0)$ (12).
--
--   Differences from the source:
--   - encoding: customer types γ with rates λ_γ and booking probabilities p_{γ,z}(k) → the aggregate rate λ and p_z(k) = λ⁻¹ Σ_γ λ_γ p_{γ,z}(k) are the data of the platform; Assumption 3.1 is imposed on p_0, p_1; reason: only λ and p_z enter the model (p. 10-11); every typed model gives such p_z satisfying Assumption 3.1, and any p_z is the one-type model
--   - reading: K homogeneous listings; Assumption 3.1 p(0) > ⋯ > p(K−1) > p(K) = 0 → 1 ≤ K; reason: the chain p(0) > ⋯ > p(K−1) presupposes at least one listing
--   - encoding: p_z(k) a booking probability → p_z(k) ≤ 1 stated in BookingAssumption (nonnegativity follows from Assumption 3.1); reason: p_z(k) is a probability; excludes nothing
--   - reading: Assumption 3.2: 0 < τ(k) ≤ τ(k+1) for k = 1, …, K−1 → τ(0) = 0, τ(k) > 0 for every k ≥ 1, τ nondecreasing on {0,…,K}; reason: τ(0) = 0 is stated on p. 59; τ(K) > 0 for K = 1 because τ(k) is the parameter of an exponential holding time (p. 10)
--   - encoding: π the unique distribution with πQ = 0 (p. 10) → ctmcStationary: the unique solution of πQ = 0, Σ_k π(k) = 1 (value 0 if not unique); reason: the solution is unique under the standing assumptions (irreducible finite birth-death chain), so the default value is never reached
--   - correction: ρ = Σ_{k=1}^{K} π(k)p(k) (2) and the normalization Σ_{k=1}^{K} π(k) = 1 (p. 10-11) → sums over the state space k = 0, …, K; reason: typo: the state space is {0,…,K}; ρ_z = Σ_k π_z(k)p_z(k) on p. 12 and Σ_{k=0}^{K−1} λp_1(k)π_1(k) in the proof of Proposition 3.1 (p. 59) include k = 0
--   - encoding: the continuous-time platform (Poisson arrivals, exponential holding times) observed through the first N customers → the law of (X_i, Z_i, Y_i)_{i≤N}: X_1 ∼ ν₁, Y_i ∼ Bernoulli(p_{Z_i}(X_i)), X_{i+1} ∼ M(X_i + Y_i, ·) with M = λ(λI − D)⁻¹ written as an explicit product; reason: this is the paper's own characterization (48)-(50) (p. 62-64); every statistic of the theorem is a function of (Z_i, Y_i)_{i≤N}
--   - reading: initial distribution not specified ("regardless of the initial distribution", Theorem 3.1) → every probability vector ν₁ for the state seen by the first customer; reason: the statement holds for every initial law; the experiment is stated from an arbitrary start
--   - encoding: ĜTE_N, V̂ar_N, T̂_N undefined when N_1 ≤ 1 or N_0 ≤ 1 (p. 12) → value 0 there (Lean's x/0 = 0); reason: the event has probability a^N + (1−a)^N + N(a(1−a)^{N−1} + a^{N−1}(1−a)) → 0, so no limit changes
--   - encoding: ⇒ and →p as N → ∞; N(0, v) → ConvInLaw (E_N[h(f_N)] → ∫ h dN(0,v) for every bounded continuous h) and ConvInProb (P_N(|f_N − c| > ε) → 0 for every ε > 0) over the finite law of the first N observations; N(0, v) = gaussianReal 0 v; reason: the definitions of convergence in distribution and in probability; N(0,0) is the Dirac mass
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Theorem 3.2, p. 14

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Theorem 3.2** (arXiv:2410.06580v4, Theorem 3.2, p. 14). Suppose `0 < a < 1`. Then
`N V̂ar_N →p (1/a) V(1) + (1/(1−a)) V(0)` (12), from an arbitrary initial distribution `ν₁`. -/
theorem theorem_3_2 {K : ℕ} (P : Platform K) (hP : P.Valid) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (ν₁ : Fin (K + 1) → ℝ) (hν₁ : IsProbVec ν₁) :
    ConvInProb (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun N ω => (N : ℝ) * ExpVar ω) (1 / a * P.V a true + 1 / (1 - a) * P.V a false) := by sorry

end InterferenceDecision
