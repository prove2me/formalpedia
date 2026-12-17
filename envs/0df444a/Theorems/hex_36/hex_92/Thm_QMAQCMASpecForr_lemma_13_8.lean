-- Prove2me | Theorems.hex_36.hex_92.Thm_QMAQCMASpecForr_lemma_13_8
-- name    : QMAQCMASpecForr.lemma_13_8
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T10:38:28.625868+00:00
-- url     : https://prove2.me/theorems/3692ce6e-5a65-54ad-9a05-59eadd268925
-- title:
--   Lemma 13.8 (p. 79): leakage bound for products of contractions under nested projectors
-- statement:
--   Let $\Pi_0\preceq\Pi_1\preceq\cdots$ be (orthogonal) projectors on a complex Hilbert space $\mathcal H$ and $A_1,\dots,A_t$ operators with $\|A_i\|_{op}\le1$ such that $\|(\mathrm{id}-\Pi_{a+b})A_i\Pi_a\|_{op}\le\varepsilon^{b+1}$ for all integers $a,b\ge0$. Then for all integers $\lambda\ge0$ and states $|\psi\rangle$ with $\Pi_0|\psi\rangle=|\psi\rangle$: $\|(\mathrm{id}-\Pi_\lambda)A_t\cdots A_1|\psi\rangle\|\le\binom{t+\lambda}{t-1}\varepsilon^{\lambda+1}$ (204).
--
--   Differences from the source:
--   - encoding: (t + lambda choose t - 1) at t = 0 → natural subtraction: (lambda choose 0) = 1; reason: at t = 0 the left side is ||(id - Pi_lambda)psi|| = 0, so both bounds hold
--   - encoding: projectors, Pi_a ⪯ Pi_b, operators → star projections (orthogonal projections) in H ->L[C] H with the Loewner order, bounded operators; reason: the same objects
-- source:
--   arXiv:2511.09551v2, Lemma 13.8, p. 79

import Mathlib

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Lemma 13.8** (arXiv:2511.09551v2, p. 79). Let `Π₀ ⪯ Π₁ ⪯ ⋯` be projectors on a Hilbert space
`ℋ` and `A₁, …, A_t` operators with `‖A_i‖_op ≤ 1` such that `‖(id − Π_{a+b}) A_i Π_a‖_op ≤
ε^{b+1}` for all integers `a, b ≥ 0`. Then for all integers `λ ≥ 0` and states `|ψ⟩` with
`Π₀|ψ⟩ = |ψ⟩`, `‖(id − Π_λ) A_t ⋯ A₁ |ψ⟩‖ ≤ (t+λ choose t−1) ε^{λ+1}` (204). -/
theorem lemma_13_8 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ℕ → (H →L[ℂ] H)) (hP : ∀ k, IsStarProjection (P k)) (hmono : ∀ k, P k ≤ P (k + 1))
    (t : ℕ) (A : Fin t → (H →L[ℂ] H)) (hA : ∀ i, ‖A i‖ ≤ 1) (ε : ℝ)
    (hleak : ∀ i a b, ‖(1 - P (a + b)) * A i * P a‖ ≤ ε ^ (b + 1)) (lam : ℕ) (ψ : H)
    (hψ : ‖ψ‖ = 1) (h0 : P 0 ψ = ψ) :
    ‖(1 - P lam) (((List.finRange t).reverse.map A).prod ψ)‖ ≤
      ((t + lam).choose (t - 1) : ℝ) * ε ^ (lam + 1) := by sorry

end QMAQCMASpecForr
