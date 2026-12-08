-- Prove2me | Theorems.hex_41.hex_18.Thm_QNonlinSingle_theorem_S3
-- name    : QNonlinSingle.theorem_S3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:54.674899+00:00
-- url     : https://prove2.me/theorems/4118ed2e-4ad4-5c1a-b3d7-bbe375d6d442
-- title:
--   Theorem S3 — CBNE solves PCE with N_U = max{1, c₂𝔅/d}, N_M ≥ c₃d^{1−1/t}𝔅^{1/t}
-- statement:
--   For every gap $\mu\in(0,1]$, accuracy $\epsilon\in(0,1)$ and failure probability $\delta\in(0,1)$ there is $c_1>0$ such that for every integer $t\ge c_1$ there are $c_2,c_3>0$ with the following property. For every $d=2^n$, state $\rho$ with largest eigenvalue $\lambda$, unit eigenvector $\psi$ and gap $\lambda-\lambda_2\ge\mu$, Hermitian $O$ with $\|O\|\le1$ and unitary $2(t+1)$-design, CBNE (Algorithm 1, order $t$) with $N_U=\lceil\max\{1,c_2\mathfrak B/d\}\rceil$ and any $N_M\ge c_3d^{1-1/t}\mathfrak B^{1/t}$ returns, with probability at least $1-\delta$, the ratio $\hat o_t/\hat p_t$ with $|\hat o_t/\hat p_t-\langle\psi|O|\psi\rangle|\le\epsilon$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - encoding: ρ = λ|ψ⟩⟨ψ| + Σ_{i≥2} λ_i|ψ_i⟩⟨ψ_i| with λ > λ₂ ≥ ⋯, λ − λ₂ ≥ µ (S88) → IsGappedState ρ λ ψ µ: ρψ = λψ, ⟨ψ|ψ⟩ = 1 and ⟨φ|ρ|φ⟩ ≤ (λ − µ)⟨φ|φ⟩ for every φ ⊥ ψ; reason: equivalent to λ_i ≤ λ − µ for every other eigenvalue; for d = 1 there is none
--   - encoding: N_U = max{1, c₂𝔅/d} (a real number) → N_U = ⌈max{1, c₂𝔅/d}⌉₊ (Nat.ceil); reason: the number of settings is an integer; the ceiling is the smallest admissible integer
--   - encoding: ℰ forms a unitary 2(t+1)-design: Φ_ℰ = Φ_H for the 2(t+1)-fold twirl (S7) → IsHaarProb μH ∧ IsExactDesign μH ν (2(t+1)) (published: equal moment operators E[U^{⊗2(t+1)} ⊗ Ū^{⊗2(t+1)}]); for the protocol law also [IsProbabilityMeasure ν]; reason: the moment operator determines the twirl channel and conversely; the instance only lets Lean form the product law of the N_U draws and repeats the probability clause of IsExactDesign
--   - encoding: U_s i.i.d. from ℰ; given U_s, N_M outcomes i.i.d. with Born probabilities ⟨b|U_sρU_s†|b⟩ → cbneLaw ν ρ N_U N_M: Σ over outcome arrays of (Π_s ν)-densities Π_{s,i} Pr_ρ(b_{s,i}|U_s); the probability of the success set; reason: the measure is exactly the law of (U_s, b_{s,i}) described in Algorithm 1 and SM p. 3
--   - reading: 'can solve the PCE task' / 'estimate ⟨ψ|O|ψ⟩ up to any constant additive error with high probability', constants c₁, c₂, c₃ independent of 𝔅 and d → ∀ µ ∈ (0,1], ϵ ∈ (0,1), δ ∈ (0,1) ∃ c₁ > 0 ∀ integer t ≥ c₁ ∃ c₂, c₃ > 0 ∀ d, ρ, O, ensemble, N_U, N_M: Pr[|ô_t/p̂_t − ⟨ψ|O|ψ⟩| ≤ ϵ] ≥ 1 − δ; reason: the proof (SM p. 17) fixes η = ϵ/2 and t ≥ ⌈log_{1−µ/3}(µη/6)⌉, then applies Theorem 1 at accuracy µ^tη/3 for that t; the estimate is the ratio ô_t/p̂_t of Algorithm 1's outputs
-- source:
--   arXiv:2605.09958v2, Theorem S3, SM p. 17 (PDF 27)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
import Definitions.hex_8c.hex_9c.Def_QNonlinSingle_PCE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Theorem S3, SM p. 17 (PDF 27): for every gap `µ ∈ (0,1]`, accuracy
`ϵ ∈ (0,1)` and failure probability `δ ∈ (0,1)` there is `c₁` such that for every integer
`t ≥ c₁` there are `c₂, c₃ > 0` with: for every `d = 2^n`, state `ρ` with top eigenpair `(λ, ψ)`
and gap `≥ µ`, observable `‖O‖ ≤ 1` and unitary `2(t+1)`-design, CBNE (Algorithm 1) with
`N_U = ⌈max{1, c₂𝔅/d}⌉` and `N_M ≥ c₃ d^{1−1/t}𝔅^{1/t}` returns with probability at least
`1 − δ` the ratio `ô_t/p̂_t` with `|ô_t/p̂_t − ⟨ψ|O|ψ⟩| ≤ ϵ` (the PCE task, Definition 1). -/
theorem theorem_S3 (mu ε δ : ℝ) (hmu0 : 0 < mu) (hmu1 : mu ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t : ℕ, c₁ ≤ (t : ℝ) →
      ∃ c₂ c₃ : ℝ, 0 < c₂ ∧ 0 < c₃ ∧
        ∀ (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (lam : ℝ) (ψ : Fin (2 ^ n) → ℂ) (O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (μH ν : Measure (U (2 ^ n))) [IsProbabilityMeasure ν] (NU NM : ℕ),
          IsGappedState ρ lam ψ mu → O.IsHermitian → opNorm O ≤ 1 →
          IsHaarProb μH → IsExactDesign μH ν (2 * (t + 1)) →
          NU = ⌈max 1 (c₂ * frakB O / (2 ^ n : ℝ))⌉₊ →
          c₃ * (2 ^ n : ℝ) ^ (1 - 1 / (t : ℝ)) * frakB O ^ (1 / (t : ℝ)) ≤ (NM : ℝ) →
          ENNReal.ofReal (1 - δ) ≤
            cbneLaw ν ρ NU NM {ω | |oHat O ω t / pHat ω t - expVal O ψ| ≤ ε} := by sorry

end QNonlinSingle
