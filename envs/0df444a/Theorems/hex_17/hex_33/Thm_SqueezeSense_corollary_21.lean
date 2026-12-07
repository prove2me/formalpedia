-- Prove2me | Theorems.hex_17.hex_33.Thm_SqueezeSense_corollary_21
-- name    : SqueezeSense.corollary_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:04.960793+00:00
-- url     : https://prove2.me/theorems/1733c571-f890-5fb2-b385-e7b660a5516f
-- title:
--   Corollary 21 — exponential separation in the CV Hypothesis Testing problem
-- statement:
--   Let the squeezing $z\ge1$ and the data depend on the pattern size $T$: $c_T\in[T]$ with $c_T=O(T^{0.99})$, and distributions $p_T,q_T$ on $\{0,1\}^T$ whose marginals agree on every subset of at most $T-c_T$ coordinates; let $\varphi$ be any pulse shape.
--   1. If $z=o(\sqrt{\log T})$, every Gaussian protocol with squeezing bounded by $z$ that solves the CV Hypothesis Testing problem needs sensing time at least $\exp(T^{1-o(1)})$.
--   2. If $z=\omega(\sqrt{\log T})$ and $\|p_T-q_T\|_1$ is bounded below by the inverse of a polynomial in $T$, some Gaussian protocol with squeezing bounded by $z$ solves it with sensing time polynomial in $T$.
--
--   Differences from the source:
--   - reading: single-mode Gaussian states, squeezing-free Gaussian unitaries and Gaussian measurements on the Fock space (App. B, E) → phase-space model: first moment and covariance matrix (vacuum covariance 1) updated by the rules (B20), (B22) and the signal displacement x̂ ↦ x̂ + ∫f (Eq. (2)); outcome laws (B36) for seeded measurements and (B43) for ideal homodyne, a homodyne outcome being recorded as (x, 0) ∈ ℝ²; reason: these rules are exactly what the paper uses for every Gaussian step (App. B, Lemma 23); every prepared state, control and measurement of Definition 11 is representable
--   - encoding: adaptive protocol whose choices are arbitrary functions of previous outcomes, with arbitrary classical (randomized) post-processing and an outcome-dependent number of experiments (Definition 11) → well-founded tree of experiments, coin nodes (internal randomness: a uniform sample of [0,1]², no sensing time) and stopping leaves carrying the answer; the adaptive choices are required to be measurable; reason: every finite run of an adaptive protocol is a branch of such a tree, any internal randomness is a measurable function of uniform draws, and measurability of decision rules is the field's standing convention (without it the success probability is undefined)
--   - reading: the final measurement is performed at time t₁ + … + t_N = T_sensing → every experiment ends by S, i.e. the protocol interacts with the signal only during [0, S]; reason: this is Definition 12's definition of the sensing time (access window [0, T_sensing]); a protocol that finishes earlier simply idles
--   - encoding: coefficients m_i, i ∈ ℕ+, with the i-th pulse on [i−1, i] → coefficients m i, i ∈ ℕ, with pulse i on [i, i+1]; reason: index shift by one; the same signals
--   - encoding: decision D̂ ∈ {P, Q} → Boolean answer, false = p and true = q; reason: naming of the two hypotheses
--   - reading: 'solves Problem 19' → each hypothesis p (answer false) and q (answer true) is identified with probability at least 2/3; reason: the success criterion of Problem 19 (worst case over the two hypotheses)
--   - reading: z = ω(√log T), z = o(√log T), sensing/computational time poly(T), exp(T^{1−o(1)}) → squeezing schedule z : ℕ → [1, ∞); z(T)/√(log T) → ∞ resp. → 0; poly(T) as ∃ k, C with the time ≤ C·T^k for every T ≥ 1; exp(T^{1−o(1)}) as ∃ ε(T) → 0 and T₀ with T_sensing ≥ exp(T^{1−ε(T)}) for all T ≥ T₀; reason: standard meaning of the asymptotic notation, made explicit
-- source:
--   arXiv:2609.38678v1, Corollary 21, p. 44

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols

open MeasureTheory ProbabilityTheory Filter Topology

namespace SqueezeSense

/-- Corollary 21 (exponential separation in the CV Hypothesis Testing problem), for a squeezing
schedule `z(T) ≥ 1` and families `c_T ∈ [T]` with `c_T = O(T^{0.99})`, `p_T`, `q_T` with marginals
agreeing on every set of at most `T - c_T` coordinates: if `z = o(√log T)`, every Gaussian protocol
with squeezing bounded by `z(T)` that solves Problem 19 uses sensing time at least
`exp(T^{1-o(1)})`; if `z = ω(√log T)` and `‖p_T - q_T‖₁ ≥ 1/poly(T)`, some Gaussian protocol with
squeezing bounded by `z(T)` solves it with sensing time polynomial in `T`. -/
theorem corollary_21 (zf : ℕ → ℝ) (hz : ∀ T, 1 ≤ zf T) (c : ℕ → ℕ)
    (p q : (T : ℕ) → PMF (Fin T → Bool)) (hc : ∀ T : ℕ, 1 ≤ T → 1 ≤ c T ∧ c T ≤ T)
    (hcO : ∃ K : ℝ, ∀ T : ℕ, 1 ≤ T → (c T : ℝ) ≤ K * (T : ℝ) ^ (0.99 : ℝ))
    (hmarg : ∀ T : ℕ, 1 ≤ T → MatchingMarginals (T - c T) (p T) (q T)) :
    (Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop (𝓝 0) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 1 ≤ T →
        ∀ (φ : ℝ → ℝ), IsPulseShape φ → ∀ (S : ℝ) (G : GTree Bool),
          IsGaussProtocol (zf T) S (pulsedSig φ) G → Solves19 T (pulsedSig φ) (p T) (q T) G →
            Real.exp ((T : ℝ) ^ (1 - ε T)) ≤ S) ∧
    (Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) atTop atTop →
      (∃ K a : ℝ, 0 < K ∧ ∀ T : ℕ, 1 ≤ T → 1 / (K * (T : ℝ) ^ a) ≤ l1Dist (p T) (q T)) →
      ∃ (k : ℕ) (C : ℝ), ∀ T : ℕ, 1 ≤ T → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
        ∃ (S : ℝ) (G : GTree Bool), IsGaussProtocol (zf T) S (pulsedSig φ) G ∧
          Solves19 T (pulsedSig φ) (p T) (q T) G ∧ S ≤ C * (T : ℝ) ^ k) := by sorry

end SqueezeSense
