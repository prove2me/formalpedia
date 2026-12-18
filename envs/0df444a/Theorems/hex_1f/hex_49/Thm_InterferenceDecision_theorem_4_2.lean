-- Prove2me | Theorems.hex_1f.hex_49.Thm_InterferenceDecision_theorem_4_2
-- name    : InterferenceDecision.theorem_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:39.65368+00:00
-- url     : https://prove2.me/theorems/1f49dcdb-dd43-5955-a3f0-f73ed20d2f52
-- title:
--   Theorem 4.2 — sign-consistent treatment under H₀: √N·ĜTE_N ⇒ N(0,(1/a+1/(1−a))V), N·V̂ar_N →p (1/a+1/(1−a))V, T̂_N ⇒ N(0,1), FPP_N → α (corrected: |T̂_N| in FPP_N; ρ, π sum from k = 0)
-- statement:
--   For the platform under the standing assumptions, suppose $0<a<1$, that $H_0$ holds ($GTE=0$) and that the treatment is sign-consistent (Definition 3.1). Then $V(0)=V(1)=:V$ (8), and, from any initial distribution of the state seen by the first customer,
--   $$\sqrt N\,\widehat{GTE}_N\Rightarrow N\big(0,(1/a+1/(1-a))V\big)\ (20),\qquad N\,\widehat{Var}_N\to_p(1/a+1/(1-a))V\ (21),\qquad\hat T_N\Rightarrow N(0,1),$$
--   and, for every level $\alpha\in(0,1)$, $FPP_N=P(|\hat T_N|>\Phi_{\alpha/2})\to\alpha$.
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
--   - reading: "By Proposition 3.1, we have p0 = p1; thus define V = V(0) = V(1)" → the conclusion contains V(0) = V(1), and V := V(0) in the limits; reason: the hypotheses are the printed ones (sign-consistent, GTE = 0), not p_0 = p_1; the equality V(0) = V(1) is part of the content
--   - correction: FPP_N = P(T̂_N > Φ_{α/2} | H0) (16, first expression) → P(|T̂_N| > Φ_{α/2}); reason: typo: the decision rule (15) rejects iff |T̂_N| > Φ_{α/2}, and the second expression of (16) uses |T̂_N|
--   - reading: α the desired false positive probability → 0 < α < 1; reason: Φ_{α/2} is defined for α/2 ∈ (0,1/2)
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Theorem 4.2, p. 23

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Theorem 4.2** (arXiv:2410.06580v4, Theorem 4.2, p. 23). Suppose `0 < a < 1`. Suppose also that
`H₀` holds, i.e. `GTE = 0`, and the treatment is sign-consistent (Definition 3.1). By Proposition 3.1,
`p₀ = p₁`; thus define `V = V(0) = V(1)` (8). Then `√N ĜTE_N ⇒ N(0, (1/a + 1/(1−a)) V)` (20),
`N V̂ar_N →p (1/a + 1/(1−a)) V` (21), `T̂_N = ĜTE_N / √V̂ar_N ⇒ N(0, 1)`, and `FPP_N → α`.

The experiment starts from an arbitrary distribution `ν₁` of the state seen by the first customer;
`FPP_N = P(|T̂_N| > Φ_{α/2})` for a level `α ∈ (0, 1)`. -/
theorem theorem_4_2 {K : ℕ} (P : Platform K) (hP : P.Valid) (a α : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (ν₁ : Fin (K + 1) → ℝ) (hν₁ : IsProbVec ν₁)
    (hSC : P.SignConsistent) (hH0 : P.GTE = 0) :
    P.V a false = P.V a true ∧
    ConvInLaw (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun N ω => Real.sqrt N * ExpGTE ω)
      (gaussianReal 0 ((1 / a + 1 / (1 - a)) * P.V a false).toNNReal) ∧
    ConvInProb (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun N ω => (N : ℝ) * ExpVar ω) ((1 / a + 1 / (1 - a)) * P.V a false) ∧
    ConvInLaw (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun _ ω => ExpT ω) (gaussianReal 0 1) ∧
    Tendsto (fun N => P.FPP a α ν₁ N) atTop (𝓝 α) := by sorry

end InterferenceDecision
