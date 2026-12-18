-- Prove2me | Theorems.hex_1a.hex_21.Thm_QNonlinSingle_lemma_S14
-- name    : QNonlinSingle.lemma_S14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:21.855731+00:00
-- url     : https://prove2.me/theorems/1a218f62-4083-524f-9ff9-561c682de066
-- title:
--   Lemma S14 — grouping the non-principal spectrum into at most 3/µ blocks
-- statement:
--   Let $\rho$ be as in (S88): largest eigenvalue $\lambda$ with unit eigenvector $\psi$ and gap $\lambda-\lambda_2\ge\mu$, $0<\mu\le1$. Then $\rho=\lambda|\psi\rangle\langle\psi|+\sum_{j=1}^mw_j\sigma_j$ where (i) the $\sigma_j$ are states with mutually orthogonal supports ($\operatorname{tr}(\sigma_i\sigma_j)=0$ for $i\ne j$), each also annihilating $\psi$; (ii) $w_j\in[\mu/3,\lambda-\mu/3]$ for $j=1..m-1$ and $w_m\in(0,\lambda-\mu/3]$; (iii) $m$ is an integer with $0\le m\le3/\mu$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - encoding: ρ = λ|ψ⟩⟨ψ| + Σ_{i≥2} λ_i|ψ_i⟩⟨ψ_i| with λ > λ₂ ≥ ⋯, λ − λ₂ ≥ µ (S88) → IsGappedState ρ λ ψ µ: ρψ = λψ, ⟨ψ|ψ⟩ = 1 and ⟨φ|ρ|φ⟩ ≤ (λ − µ)⟨φ|φ⟩ for every φ ⊥ ψ; reason: equivalent to λ_i ≤ λ − µ for every other eigenvalue; for d = 1 there is none
--   - generalization: conclusion (i): the σ_j have mutually orthogonal supports → additionally σ_j ψ = 0 for every j; reason: the construction (S93) groups eigenvectors ψ_i, i ≥ 2, so it holds; the printed conclusion is a sub-conjunct
-- source:
--   arXiv:2605.09958v2, Lemma S14, SM p. 17 (PDF 27)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_8c.hex_9c.Def_QNonlinSingle_PCE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S14, SM p. 17 (PDF 27): a state as in (S88) (largest eigenvalue
`λ` with eigenvector `ψ`, gap `λ − λ₂ ≥ µ`, `0 < µ ≤ 1`) decomposes as
`ρ = λ|ψ⟩⟨ψ| + Σ_{j=1}^m w_j σ_j` with states `σ_j` of mutually orthogonal supports (each also
orthogonal to `ψ`), `w_j ∈ [µ/3, λ − µ/3]` for `j < m`, `w_m ∈ (0, λ − µ/3]`, `0 ≤ m ≤ 3/µ`. -/
theorem lemma_S14 (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (lam : ℝ) (ψ : Fin (2 ^ n) → ℂ) (mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu ≤ 1) (hρ : IsGappedState ρ lam ψ mu) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (σ : Fin m → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      (m : ℝ) ≤ 3 / mu ∧
      (∀ j, IsDensity (σ j)) ∧
      (∀ i j, i ≠ j → (σ i * σ j).trace = 0) ∧
      (∀ j, σ j *ᵥ ψ = 0) ∧
      ρ = (lam : ℂ) • vecMulVec ψ (star ψ) + ∑ j, (w j : ℂ) • σ j ∧
      (∀ j : Fin m, (j : ℕ) + 1 < m → mu / 3 ≤ w j ∧ w j ≤ lam - mu / 3) ∧
      (∀ j : Fin m, (j : ℕ) + 1 = m → 0 < w j ∧ w j ≤ lam - mu / 3) := by sorry

end QNonlinSingle
