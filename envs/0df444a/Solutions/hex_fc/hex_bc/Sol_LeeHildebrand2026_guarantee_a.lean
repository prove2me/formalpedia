-- Prove2me | solution 1 for LeeHildebrand2026.guarantee_a
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:15:37.311478+00:00
-- url     : https://prove2.me/submissions/f60af621-86f7-47fd-b52a-40ce0940c412

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib
open LeeHildebrand2026

open Finset

theorem solution {m n : ℕ} (A B : Fin m → Fin n → ℝ) (S₁ : Finset (Fin m)) (S₂ : Finset (Fin n)) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (h : IsSampledNash A B S₁ S₂ x y)
    (h₁ : ∀ i, i ∉ S₁ → rowPay A i y < payoff A x y)
    (h₂ : ∀ j, j ∉ S₂ → rowPay (fun j i => B i j) j x < payoff B x y) :
    IsNash A B x y := by
  have hA : ∀ x', payoff A x' y = ∑ i, x' i * rowPay A i y := by
    intro x'; unfold payoff rowPay
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hB : ∀ y', payoff B x y' = ∑ j, y' j * rowPay (fun j i => B i j) j x := by
    intro y'; unfold payoff rowPay
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hsingle : ∀ {k : ℕ} (i : Fin k), IsMixed (Pi.single i (1:ℝ) : Fin k → ℝ) := by
    intro k i; refine ⟨fun j => ?_, by simp⟩
    by_cases h : j = i <;> simp [Pi.single_apply, h]
  have hev : ∀ {k : ℕ} (i : Fin k) (f : Fin k → ℝ), ∑ j, (Pi.single i (1:ℝ) : Fin k → ℝ) j * f j = f i := by
    intro k i f; simp [Pi.single_apply]
  have havg : ∀ {k : ℕ} (z : Fin k → ℝ) (f : Fin k → ℝ) (P : ℝ), IsMixed z → (∀ i, f i ≤ P) →
      ∑ i, z i * f i ≤ P := by
    intro k z f P hz hf
    calc ∑ i, z i * f i ≤ ∑ i, z i * P :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hz.1 i)
      _ = P := by rw [← Finset.sum_mul, hz.2, one_mul]
  obtain ⟨hx, hy, hsx, hsy, h1, h2⟩ := h
  have hsingS : ∀ {k : ℕ} (S : Finset (Fin k)) (i : Fin k), i ∈ S → SupportedOn (Pi.single i (1:ℝ) : Fin k → ℝ) S := by
    intro k S i hi l hl
    have : l ≠ i := fun e => hl (e ▸ hi)
    simp [Pi.single_apply, this]
  have r1 : ∀ i, rowPay A i y ≤ payoff A x y := by
    intro i
    by_cases hi : i ∈ S₁
    · have := h1 _ (hsingle i) (hsingS S₁ i hi); rw [hA (Pi.single i 1), hev] at this; exact this
    · exact (h₁ i hi).le
  have r2 : ∀ j, rowPay (fun j i => B i j) j x ≤ payoff B x y := by
    intro j
    by_cases hj : j ∈ S₂
    · have := h2 _ (hsingle j) (hsingS S₂ j hj); rw [hB (Pi.single j 1), hev] at this; exact this
    · exact (h₂ j hj).le
  refine ⟨hx, hy, fun x' hx' => ?_, fun y' hy' => ?_⟩
  · rw [hA x']; exact havg _ _ _ hx' r1
  · rw [hB y']; exact havg _ _ _ hy' r2


