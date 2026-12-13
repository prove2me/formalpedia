-- Prove2me | Theorems.hex_23.hex_cf.Thm_SqueezeSense_theorem_51
-- name    : SqueezeSense.theorem_51
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:43.571247+00:00
-- url     : https://prove2.me/theorems/23cf6790-4127-5d63-9e6c-34dcb4c677bc
-- title:
--   Theorem 51 — Table II: polynomial computational time for $z\ge2\sqrt{2\log(10T)}$
-- statement:
--   Let $T\in\mathbb N_+$ and $z\ge2\sqrt{2\log(10T)}$. The algorithm of Table II is a Gaussian protocol with squeezing bounded by $z$ that solves the CV Learning Parity problem with success probability at least $2/3$, using sensing time $T_{\mathrm{sensing}}=25T^2$ and computational time polynomial in $T$.
--
--   Differences from the source:
--   - reading: single-mode Gaussian states, squeezing-free Gaussian unitaries and Gaussian measurements on the Fock space (App. B, E) → phase-space model: first moment and covariance matrix (vacuum covariance 1) updated by the rules (B20), (B22) and the signal displacement x̂ ↦ x̂ + ∫f (Eq. (2)); outcome laws (B36) for seeded measurements and (B43) for ideal homodyne, a homodyne outcome being recorded as (x, 0) ∈ ℝ²; reason: these rules are exactly what the paper uses for every Gaussian step (App. B, Lemma 23); every prepared state, control and measurement of Definition 11 is representable
--   - encoding: adaptive protocol whose choices are arbitrary functions of previous outcomes, with arbitrary classical (randomized) post-processing and an outcome-dependent number of experiments (Definition 11) → well-founded tree of experiments, coin nodes (internal randomness: a uniform sample of [0,1]², no sensing time) and stopping leaves carrying the answer; the adaptive choices are required to be measurable; reason: every finite run of an adaptive protocol is a branch of such a tree, any internal randomness is a measurable function of uniform draws, and measurability of decision rules is the field's standing convention (without it the success probability is undefined)
--   - reading: the final measurement is performed at time t₁ + … + t_N = T_sensing → every experiment ends by S, i.e. the protocol interacts with the signal only during [0, S]; reason: this is Definition 12's definition of the sensing time (access window [0, T_sensing]); a protocol that finishes earlier simply idles
--   - encoding: coefficients m_i, i ∈ ℕ+, with the i-th pulse on [i−1, i] → coefficients m i, i ∈ ℕ, with pulse i on [i, i+1]; reason: index shift by one; the same signals
--   - reading: computational time: total running time including classical post-processing (Definition 12, no cost model) → S + one elementary operation per outcome test + the number of steps of a Mathlib Turing.FinTM2 machine that computes the answer from the tested bits (preceded by an advice string of the protocol's constants and, for Problem 17, by s̄); one machine and one bound for all T (and z); only readout protocols (fixed experiments, one elementary test per outcome) are given a computational time; reason: the paper fixes no cost model; this one counts exactly the operations of the paper's post-processing (one threshold per outcome, then F₂ linear algebra or counting on bits) and keeps the bound uniform in T
-- source:
--   arXiv:2609.38678v1, Theorem 51, p. 103

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Theorem 51: for `T ≥ 1` and `z ≥ 2√(2 log(10T))`, the algorithm of Table II is a Gaussian
protocol with squeezing bounded by `z` that solves Problem 14 with success probability at least
`2/3` using sensing time `25T²`, with computational time polynomial in `T`: one Turing machine
decodes for all `T`, and sensing time + outcome tests + decoding steps ≤ `C T^k`. -/
theorem theorem_51 :
    ∃ (k : ℕ) (C : ℝ) (tm : Turing.FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool),
      ∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 2 * Real.sqrt (2 * Real.log (10 * T)) ≤ z →
        ∀ (φ : ℝ → ℝ), IsPulseShape φ →
          IsGaussProtocol z (25 * (T : ℝ) ^ 2) (pulsedSig φ) (tableII T z) ∧
            Solves14 T (pulsedSig φ) (tableII T z) ∧
            ∃ adv : List Bool,
              CompTimeLe (ι := Unit) (25 * (T : ℝ) ^ 2) (25 * T * T) (fun _ bs => adv ++ bs)
                (fun _ bs => List.ofFn (decTableII T (25 * T) bs)) tm ein eout (C * (T : ℝ) ^ k) := by sorry

end SqueezeSense
