-- Prove2me | solution 1 for CliffordCert.Optimal.optimal_sample_complexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:32:29.375784+00:00
-- url     : https://prove2.me/submissions/f0dbff21-2cf3-4de6-a40b-4d91aee56cbe

import Theorems.hex_6f.hex_01.Thm_CliffordCert_Optimal_private_coin_lower_bound
import Theorems.hex_99.hex_f9.Thm_CliffordCert_Optimal_certification_upper_bound
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open CliffordCert.Optimal

theorem solution :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      (∀ (n q : ℕ), 1 ≤ q → q ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∀ m : ℕ, FeasibleBudget (Bits n) (Bits q) ε m →
          c * (2 : ℝ)^(3*n) / ((2 : ℝ)^(2*q) * ε^2) ≤ (m : ℝ)) ∧
      (∀ (n q : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n),
        ∃ C : EncoderFamily n q,
        0 < C.length ∧ (C.length : ℝ) ≤ 6 * (2 : ℝ)^(2*n) / (2 : ℝ)^(2*q) ∧
        ∀ (σ : Mat (Bits n)) (ε : ℝ), IsState σ → 0 < ε → ε ≤ 1 →
          2 ≤ blockSize n ε ∧
          ((C.length * blockSize n ε : ℕ) : ℝ) ≤ 774 * (2 : ℝ)^(3*n) / ((2 : ℝ)^(2*q) * ε^2) ∧
          (∀ j, WildeQIT.EntBreaking.IsQuantumChannel (blockSchedule hqn C ε j)) ∧
          IsEffect (blockEffect hqn C σ ε) ∧
          (∀ ρ, IsState ρ → born (tensorStates (fun j => blockSchedule hqn C ε j ρ))
            (blockEffect hqn C σ ε) = blockAcceptance hqn C σ ρ ε) ∧
          (2 / 3 : ℝ) ≤ blockAcceptance hqn C σ σ ε ∧
          ∀ ρ, IsState ρ → ε ≤ WildeQIT.traceNorm (ρ - σ) → blockAcceptance hqn C σ ρ ε ≤ 1 / 3) := by
  obtain ⟨c, ε₀, hc, hε₀, hε₁, h⟩ := private_coin_lower_bound
  exact ⟨c, ε₀, hc, hε₀, hε₁, h, fun n q hq hqn => certification_upper_bound n q hq hqn⟩
