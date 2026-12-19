-- Prove2me | solution 1 for LogUtilityMarketMaker.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:48:45.479893+00:00
-- url     : https://prove2.me/submissions/9fea15ae-8ec8-4232-a26b-e9342f248ad1

import Mathlib
import Definitions.hex_7f.hex_61.Def_LogUtilityMarketMaker_SortedWeights
open LogUtilityMarketMaker Finset

private lemma shiftBound (n r : ℕ) (a b : ℕ → ℝ) (B : ℝ)
    (h₀ : ∀ i, 0 ≤ a i) (h₁ : ∀ i, a i ≤ B) (hs : ∀ i, a (r+i) ≤ b i) :
    B + ∑ i ∈ range n, a i * 2^i ≤ (2:ℝ)^r * (B + ∑ i ∈ range n, b i * 2^i) := by
  have initial (m : ℕ) : B + ∑ i ∈ range m, a i * 2^i ≤ 2^m * B := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ← add_assoc, pow_succ]
      linarith [mul_le_mul_of_nonneg_right (h₁ m) (by positivity : (0:ℝ) ≤ 2^m)]
  calc
    _ ≤ B + ∑ i ∈ range (r+n), a i * 2^i := by
      apply add_le_add_right
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun i _ _ => mul_nonneg (h₀ i) (by positivity))
    _ ≤ _ := by
      rw [sum_range_add, ← add_assoc, mul_add, mul_sum]
      apply add_le_add (initial r)
      apply sum_le_sum
      intro i _
      rw [pow_add]
      calc
        _ ≤ b i * (2^r * 2^i) := mul_le_mul_of_nonneg_right (hs i) (by positivity)
        _ = _ := by ring

theorem solution {Ω : Type*} (n c : ℕ) (w : Ω → ℝ) (hw : ∀ ω, 0 < w ω) (e : Fin (2 ^ n) ≃ Ω)
    (hsorted : Antitone (w ∘ e)) :
    binWeight w e 0 + ∑ i ∈ range n, binWeight w e (i + 1 - c) * 2 ^ i ≤
      2 ^ (c + 1) *
        (binWeight w e 0 + ∑ i ∈ range n, binWeight w e (min (i + 2) n) * 2 ^ i) := by
  have anti : Antitone (binWeight w e) := by
    intro i j hij
    unfold binWeight
    apply hsorted
    exact min_le_min (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) hij) 1) le_rfl
  apply shiftBound n (c+1) (fun i => binWeight w e (i+1-c))
    (fun i => binWeight w e (min (i+2) n)) (binWeight w e 0)
  · intro i; exact (hw _).le
  · intro i; exact anti (Nat.zero_le _)
  · intro i; apply anti; omega
