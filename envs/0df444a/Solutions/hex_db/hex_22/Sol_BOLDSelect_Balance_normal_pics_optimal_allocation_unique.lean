-- Prove2me | solution 1 for BOLDSelect.Balance.normal_pics_optimal_allocation_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T15:54:09.873487+00:00
-- url     : https://prove2.me/submissions/a31a1e50-f13d-447b-93d9-118c9b6d1c86

import Theorems.hex_b1.hex_f9.Thm_BOLDSelect_Balance_normal_optimal_total_balance
import Theorems.hex_9a.hex_ff.Thm_BOLDSelect_Balance_normal_optimal_individual_balance
import Theorems.hex_07.hex_c1.Thm_BOLDSelect_Balance_normal_balance_solution_unique

open Finset

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (μ s : Fin M → ℝ) (hs : ∀ x, 0 < s x)
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hμ : ∀ x, x ≠ xstar → μ x < μ xstar) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (μ xstar - μ x) ^ 2 / (2 * (s xstar / γ xstar + s x / γ x))
    ∀ α β : Fin M → ℝ, (∀ x, 0 < α x) → ∑ x, α x = 1 → (∀ x, 0 < β x) → ∑ x, β x = 1 →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E α) →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E β) → α = β := by
  intro E α β hα hα1 hβ hβ1 hoptα hoptβ
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty {x : Fin M // x ≠ xstar} := ⟨⟨x0, hx0⟩⟩
  have conv : ∀ γ : Fin M → ℝ,
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E γ) →
      ∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar →
        (μ y - μ xstar) ^ 2 / (2 * (s xstar / δ xstar + s y / δ y)) ≤
        (μ x - μ xstar) ^ 2 / (2 * (s xstar / γ xstar + s x / γ x)) := by
    intro γ hopt δ hδ hδ1
    obtain ⟨y, hy⟩ := exists_eq_ciInf_of_finite (f := fun x : {x : Fin M // x ≠ xstar} =>
      (μ xstar - μ x) ^ 2 / (2 * (s xstar / δ xstar + s x / δ x)))
    refine ⟨y.1, y.2, fun x hx => ?_⟩
    have h1 : (μ xstar - μ x) ^ 2 / (2 * (s xstar / γ xstar + s x / γ x)) =
        (μ x - μ xstar) ^ 2 / (2 * (s xstar / γ xstar + s x / γ x)) := by ring
    have h2 : (μ xstar - μ y.1) ^ 2 / (2 * (s xstar / δ xstar + s y.1 / δ y.1)) =
        (μ y.1 - μ xstar) ^ 2 / (2 * (s xstar / δ xstar + s y.1 / δ y.1)) := by ring
    rw [← h1, ← h2]
    refine le_trans (le_of_eq hy) (le_trans (hopt δ hδ hδ1) ?_)
    exact ciInf_le (f := fun x : {x : Fin M // x ≠ xstar} =>
      (μ xstar - μ x) ^ 2 / (2 * (s xstar / γ xstar + s x / γ x)))
      (Finite.bddBelow_range _) ⟨x, hx⟩
  have h8 : ∀ γ : Fin M → ℝ, (∀ x, 0 < γ x) → ∑ x, γ x = 1 →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E γ) →
      ∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / (s xstar / γ xstar + s x / γ x) =
        (μ y - μ xstar) ^ 2 / (s xstar / γ xstar + s y / γ y) := by
    intro γ hγ hγ1 hopt x y hx hy
    have h := normal_optimal_individual_balance μ s γ xstar hs hμ hγ hγ1 (conv γ hopt) x y hx hy
    rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap] at h
    have := congrArg (· * 2) h
    simpa [div_mul_cancel₀] using this
  exact normal_balance_solution_unique μ s α β xstar hs hμ hα hα1
    (normal_optimal_total_balance μ s α xstar hs hμ hα hα1 x0 hx0 (conv α hoptα))
    (h8 α hα hα1 hoptα) hβ hβ1
    (normal_optimal_total_balance μ s β xstar hs hμ hβ hβ1 x0 hx0 (conv β hoptβ))
    (h8 β hβ hβ1 hoptβ)


