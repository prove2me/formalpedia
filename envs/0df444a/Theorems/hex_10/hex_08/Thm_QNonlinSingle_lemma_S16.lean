-- Prove2me | Theorems.hex_10.hex_08.Thm_QNonlinSingle_lemma_S16
-- name    : QNonlinSingle.lemma_S16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:22.880561+00:00
-- url     : https://prove2.me/theorems/100805ce-e48f-52ea-8633-9411e309b07a
-- title:
--   Lemma S16 — the ratio of µ^tη/3-accurate estimates is η-accurate
-- statement:
--   Let $\rho$ be as in (S88) with gap $\mu\in(0,1]$, $0<\eta<1$, $t\ge1$ an integer, $O$ an observable with $\|O\|\le1$ and $\hat o_t,\hat p_t\in\mathbb R$ with $|\hat o_t-\operatorname{tr}(O\rho^t)|\le\mu^t\eta/3$ and $|\hat p_t-\operatorname{tr}(\rho^t)|\le\mu^t\eta/3$. Then $|\hat o_t/\hat p_t-\operatorname{tr}(O\rho^t)/\operatorname{tr}(\rho^t)|\le\eta$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - encoding: ρ = λ|ψ⟩⟨ψ| + Σ_{i≥2} λ_i|ψ_i⟩⟨ψ_i| with λ > λ₂ ≥ ⋯, λ − λ₂ ≥ µ (S88) → IsGappedState ρ λ ψ µ: ρψ = λψ, ⟨ψ|ψ⟩ = 1 and ⟨φ|ρ|φ⟩ ≤ (λ − µ)⟨φ|φ⟩ for every φ ⊥ ψ; reason: equivalent to λ_i ≤ λ − µ for every other eigenvalue; for d = 1 there is none
-- source:
--   arXiv:2605.09958v2, Lemma S16, SM p. 19 (PDF 29)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_8c.hex_9c.Def_QNonlinSingle_PCE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S16, SM p. 19 (PDF 29): for a state as in (S88) with gap `µ`,
`0 < η < 1`, an integer `t ≥ 1`, `‖O‖ ≤ 1` and reals `ô_t`, `p̂_t` within `µ^tη/3` of
`tr(Oρ^t)` and `tr(ρ^t)`: `|ô_t/p̂_t − tr(Oρ^t)/tr(ρ^t)| ≤ η`. -/
theorem lemma_S16 (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (lam : ℝ) (ψ : Fin (2 ^ n) → ℂ) (mu η : ℝ) (t : ℕ)
    (O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (oh ph : ℝ) (hmu0 : 0 < mu) (hmu1 : mu ≤ 1) (hρ : IsGappedState ρ lam ψ mu)
    (hη0 : 0 < η) (hη1 : η < 1) (ht : 1 ≤ t) (hO : O.IsHermitian) (hOn : opNorm O ≤ 1)
    (hoh : |oh - obsMoment O ρ t| ≤ mu ^ t * η / 3)
    (hph : |ph - moment ρ t| ≤ mu ^ t * η / 3) :
    |oh / ph - obsMoment O ρ t / moment ρ t| ≤ η := by sorry

end QNonlinSingle
