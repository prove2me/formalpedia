-- Prove2me | Theorems.hex_3d.hex_80.Thm_SqueezeSense_theorem_50
-- name    : SqueezeSense.theorem_50
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:18.705324+00:00
-- url     : https://prove2.me/theorems/3d808410-b4a7-55e8-9e94-7c97d27cc71a
-- title:
--   Theorem 50 — the Table I protocol solves CV Learning Parity
-- statement:
--   Let $T\in\mathbb N_+$ and $z\ge1$. The algorithm of Table I is a Gaussian protocol with squeezing bounded by $z$ that solves the CV Learning Parity problem (Problem 14) with success probability at least $2/3$ (for every hidden $s$ and every pulse shape), using sensing time
--   $$T_{\mathrm{sensing}}=T\Big\lceil8\exp\big(4e^{-z^2/4}T\big)\log\big(3\cdot2^T\big)\Big\rceil\qquad\text{(I3)}.$$
--
--   Differences from the source:
--   - reading: single-mode Gaussian states, squeezing-free Gaussian unitaries and Gaussian measurements on the Fock space (App. B, E) → phase-space model: first moment and covariance matrix (vacuum covariance 1) updated by the rules (B20), (B22) and the signal displacement x̂ ↦ x̂ + ∫f (Eq. (2)); outcome laws (B36) for seeded measurements and (B43) for ideal homodyne, a homodyne outcome being recorded as (x, 0) ∈ ℝ²; reason: these rules are exactly what the paper uses for every Gaussian step (App. B, Lemma 23); every prepared state, control and measurement of Definition 11 is representable
--   - encoding: adaptive protocol whose choices are arbitrary functions of previous outcomes, with arbitrary classical (randomized) post-processing and an outcome-dependent number of experiments (Definition 11) → well-founded tree of experiments, coin nodes (internal randomness: a uniform sample of [0,1]², no sensing time) and stopping leaves carrying the answer; the adaptive choices are required to be measurable; reason: every finite run of an adaptive protocol is a branch of such a tree, any internal randomness is a measurable function of uniform draws, and measurability of decision rules is the field's standing convention (without it the success probability is undefined)
--   - reading: the final measurement is performed at time t₁ + … + t_N = T_sensing → every experiment ends by S, i.e. the protocol interacts with the signal only during [0, S]; reason: this is Definition 12's definition of the sensing time (access window [0, T_sensing]); a protocol that finishes earlier simply idles
--   - encoding: coefficients m_i, i ∈ ℕ+, with the i-th pulse on [i−1, i] → coefficients m i, i ∈ ℕ, with pulse i on [i, i+1]; reason: index shift by one; the same signals
--   - reading: step 17: 'find r′ such that Y_{r′} = max{Y_r : r ≠ 0}' → any tie-breaking rule returning a non-zero maximizer (IsMaxPick); reason: the table does not specify the tie-break; the statement holds for every choice
--   - reading: the remarks that the computational time is exponential and that the sensing time is polynomial for z = ω(√log T) → not stated; reason: commentary after the theorem; the polynomial sensing time is a consequence of (I3)
-- source:
--   arXiv:2609.38678v1, Theorem 50, p. 96

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Theorem 50: for `T ≥ 1`, `z ≥ 1` and every pulse shape `φ`, the algorithm of Table I (with any
maximizing choice in step 17) is a Gaussian protocol with squeezing bounded by `z` that solves
Problem 14 with success probability at least `2/3`, using sensing time
`T_sensing = T ⌈8 exp(4 e^{-z²/4} T) log(3·2^T)⌉` (I3). -/
theorem theorem_50 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (φ : ℝ → ℝ) (hφ : IsPulseShape φ)
    (pick : ((Fin T → Bool) → ℕ) → (Fin T → Bool)) (hpick : IsMaxPick pick) :
    IsGaussProtocol z ((T : ℝ) * nTableI T z) (pulsedSig φ) (tableI T z pick) ∧
      Solves14 T (pulsedSig φ) (tableI T z pick) := by sorry

end SqueezeSense
