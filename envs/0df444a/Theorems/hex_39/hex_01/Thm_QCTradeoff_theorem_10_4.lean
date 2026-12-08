-- Prove2me | Theorems.hex_39.hex_01.Thm_QCTradeoff_theorem_10_4
-- name    : QCTradeoff.theorem_10_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:54.736483+00:00
-- url     : https://prove2.me/theorems/39016d1c-001b-5f6a-b89d-6cc7230a4552
-- title:
--   Theorem 10.4 — infinite sources: $Q^*(R)=M(E,R)$
-- statement:
--   For any infinite source $E=(\Omega,P,\phi)$ (a probability space with a measurable map into the pure states of $\mathbb C^d$) and every $R\ge0$,
--   $$Q^*(R)=M(E,R),$$
--   with $M(E,R)=\inf_p\{S(A:B|C):S(A:C)\le R\}$ over Markov kernels $p:\Omega\to\Omega_C$ into arbitrary measurable spaces (the measure-theoretic quantities of Section 10.1); codes use a finite classical register.
--
--   Differences from the source:
--   - encoding: R a classical rate → hypothesis 0 ≤ R; reason: rates are nonnegative throughout the paper; for R < 0 the defining sets are empty
--   - encoding: Markov-kernel encoder Ωⁿ → S(H_B) × Ω_C (Eq. (128)) and the averaged output (131) → a measurable classical-quantum encoding ω̄ ↦ Σ_j p(j|ω̄) ω_{ω̄,j} ⊗ |j⟩⟨j| (the barycenter of the kernel); reason: the decoder is linear, so the fidelity (132) depends on the kernel only through this barycentric state; each such state is the output of a kernel
--   - encoding: M(E, R) and the information quantities, real or +∞ → values in [0, ∞] (ℝ≥0∞); Q*(R) compared through ENNReal.ofReal; reason: S(A : C) may be +∞ (p. 38); Q*(R) ≥ 0, so ofReal is injective on its range
--   - reading: S(A : B|C) = ∫ q(dj) S(∫ q(dω|j) |ϕ_ω⟩⟨ϕ_ω|) with the Bayesian kernel q(·|j) on Ω → the barycenter of the conditional law of the state ϕ_ω given j (Measure.condKernel of the joint law of (j, ϕ_ω) on Ω_C × S(H)); reason: the integral of ϕ_ω against q(dω|j) is the barycenter of the image law of ϕ under q(·|j); disintegrating on the standard Borel state space needs no assumption on Ω
--   - encoding: measurable ϕ : Ω → P(H) ⊂ S(H) → ϕ : Ω → matrices, each a rank-one projector |v⟩⟨v| of a unit vector, entrywise measurable; reason: the Borel structure of the finite-dimensional state space is that of its entries
--   - encoding: squared fidelity F(ρ, ω) of Eq. (6) → ⟨ϕ|ρ|ϕ⟩ against the pure state |ϕ⟩ (Eq. (7)); reason: every fidelity in the statement has a pure second argument, where (6) and (7) agree
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Theorem 10.4, p. 42

import Mathlib
import Definitions.hex_2d.hex_6c.Def_QCTradeoff_InfiniteSource

set_option autoImplicit false

open Matrix
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QCTradeoff

/-- **Theorem 10.4** (arXiv:quant-ph/0204038v1, p. 42). For any infinite source `E = (Ω, P, ϕ)` and
`R ≥ 0`, `Q*(R) = M(E, R)`. -/
theorem theorem_10_4 {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
    (P : Measure Ω) [IsProbabilityMeasure P] (ϕ : Ω → Matrix H H ℂ) (hϕ : IsPureSourceMap ϕ)
    (R : ℝ) (hR : 0 ≤ R) :
    ENNReal.ofReal (QstarInf P ϕ R) = MInf P ϕ R := by sorry

end QCTradeoff
