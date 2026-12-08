-- Prove2me | Theorems.hex_21.hex_79.Thm_StreamDQI_lemma_5_3
-- name    : StreamDQI.lemma_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:11.592835+00:00
-- url     : https://prove2.me/theorems/2179be9f-828e-5bcd-8d98-d7b12339a6bc
-- title:
--   Lemma 5.3 (p. 22): a uniform r-subset with r ≤ εn/4 isolates every fixed error with probability ≥ 1 − 1/n
-- statement:
--   Fix $\tau\in(0,1/2)$, $d=\lfloor\tau n\rfloor$, and $\varepsilon\in(0,1)$ with $\varepsilon>8(1/2-\sqrt{\tau(1-\tau)})$. There is $C$ depending only on $\tau$ such that for every $\ell\ge1$ and prime $q\ge C\ell\log_2(\ell+1)$ there is an integer $r\le\varepsilon n/4$ with: for a uniform $r$-subset $R\subseteq[n]$ and every $e\in B_d$, $\Pr_R[e\notin G_R]\le1/n$; and every unit vector $\psi$ satisfies $\mathbb E_R\|(I-\Pi_R)\psi\|^2\le\sum_{e\notin B_d}|\langle e|\psi\rangle|^2+1/n$ (5.4).
--
--   Differences from the source:
--   - generalization: the Section 5.1 parameters: α ∈ (0,1), ε = 1 − α, λ ∈ (0,1/2) with β = 1/2 + √(λ(1−λ)) > 1 − ε/8, τ ∈ (λ, 1/2) → any τ ∈ (0,1/2) and any ε ∈ (0,1) with ε > 8(1/2 − √(τ(1−τ))); reason: the proof uses only this inequality (p. 23: "Our choice of λ < τ gives ε > 8(1/2 − √(τ(1−τ)))"), which the Section 5.1 parameters imply; λ does not enter the statement
--   - encoding: q ≥ Ω_τ(ℓ log(ℓ+1)) → q ≥ C·ℓ·log₂(ℓ+1) with C depending on τ; reason: ℓ log₂(ℓ+1) ≥ 1, so the threshold also covers q ≥ Ω_τ(1)
-- source:
--   arXiv:2610.01902v2, Lemma 5.3, p. 22

import Mathlib
import Definitions.hex_01.hex_ae.Def_StreamDQI_DQIState

set_option autoImplicit false

namespace StreamDQI

/-- **Lemma 5.3** (arXiv:2610.01902v2, p. 22). Fix `τ ∈ (0, 1/2)`, `d = ⌊τ n⌋`, and `ε ∈ (0, 1)`
with `ε > 8(1/2 − √(τ(1 − τ)))` (implied by the Section 5.1 choice `λ < τ`,
`β = 1/2 + √(λ(1 − λ)) > 1 − ε/8`, p. 23). For `q ≥ Ω_τ(ℓ log(ℓ + 1))` there is an integer
`r ≤ ε n/4` such that for a uniform `r`-subset `R ⊆ [n]` and every fixed `e ∈ B_d`,
`Pr_R[e ∉ G_R] ≤ 1/n`; consequently every unit vector `|ψ⟩` satisfies
`E_R ‖(I − Π_R)|ψ⟩‖² ≤ ∑_{e ∉ B_d} |⟨e|ψ⟩|² + 1/n` (5.4). -/
theorem lemma_5_3 (τ : ℝ) (hτ : 0 < τ) (hτ' : τ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → 8 * (1 / 2 - Real.sqrt (τ * (1 - τ))) < ε →
      ∀ (ℓ q : ℕ) [Fact q.Prime], 1 ≤ ℓ → C * ((ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) + 1)) ≤ q →
        ∃ r : ℕ, (r : ℝ) ≤ ε * ((q : ℝ) - 1) / 4 ∧
          (∀ e ∈ ball (ℓ := ℓ) (dTau τ q : ℤ),
            avgSubset (q - 1) r (fun R => if e ∈ isoSet τ R then 0 else 1) ≤
              1 / ((q : ℝ) - 1)) ∧
          (∀ ψ : (Fin (q - 1) → Sym q ℓ) → ℂ, ∑ e, ‖ψ e‖ ^ 2 = 1 →
            avgSubset (q - 1) r (fun R => ∑ e ∈ (isoSet τ R)ᶜ, ‖ψ e‖ ^ 2) ≤
              ∑ e ∈ (ball (ℓ := ℓ) (dTau τ q : ℤ))ᶜ, ‖ψ e‖ ^ 2 + 1 / ((q : ℝ) - 1)) := by sorry

end StreamDQI
