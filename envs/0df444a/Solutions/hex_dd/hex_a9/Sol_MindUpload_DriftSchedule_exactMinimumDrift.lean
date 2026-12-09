-- Prove2me | solution 1 for MindUpload.DriftSchedule.exactMinimumDrift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:55:43.012735+00:00
-- url     : https://prove2.me/submissions/fd8c2ef2-bbd5-41df-8f85-312f2cfb7f3b

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace DSSol

def Balanced (n : ℕ) (p : ℕ → ℤ) : Prop :=
  p 0 = 0 ∧ p n = 0 ∧
    ∀ i, i < n → p (i+1) = p i+1 ∨ p (i+1) = p i-1

def Bias (n : ℕ) (p d : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, (p (i+1)-p i)*d i

def Allowed (n : ℕ) (b d : ℕ → ℤ) : Prop :=
  ∀ i, i < n → |d i-d (i-1)| ≤ b i

def Limit (n : ℕ) (b : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, if i%2=1 then b i else 0

lemma upper (b d : ℕ → ℤ) : ∀ m : ℕ, Allowed (2*m) b d →
    |Bias (2*m) (fun i => ((i % 2 : ℕ) : ℤ)) d| ≤ Limit (2*m) b := by
  intro m
  induction m with
  | zero => intro _; simp [Bias, Limit]
  | succ m ih =>
    intro h
    have h' : Allowed (2*m) b d := fun i hi => h i (by omega)
    have hb := h (2*m+1) (by omega)
    have e1 : Bias (2*(m+1)) (fun i => ((i % 2 : ℕ) : ℤ)) d
        = Bias (2*m) (fun i => ((i % 2 : ℕ) : ℤ)) d + (d (2*m) - d (2*m+1)) := by
      simp only [Bias, show 2*(m+1) = 2*m+1+1 by ring, Finset.sum_range_succ]
      have a1 : (2*m+1+1) % 2 = 0 := by omega
      have a2 : (2*m+1) % 2 = 1 := by omega
      have a3 : (2*m) % 2 = 0 := by omega
      rw [a1, a2, a3]; push_cast; ring
    have e2 : Limit (2*(m+1)) b = Limit (2*m) b + b (2*m+1) := by
      simp only [Limit, show 2*(m+1) = 2*m+1+1 by ring, Finset.sum_range_succ]
      have a2 : (2*m+1) % 2 = 1 := by omega
      have a3 : (2*m) % 2 = 0 := by omega
      simp [a2, a3]
    rw [e1, e2]
    have := ih h'
    simp only [show 2*m+1-1 = 2*m by omega] at hb
    have : |d (2*m) - d (2*m+1)| ≤ b (2*m+1) := by rw [abs_sub_comm]; exact hb
    calc _ ≤ |Bias (2*m) (fun i => ((i % 2 : ℕ) : ℤ)) d| + |d (2*m) - d (2*m+1)| := abs_add_le _ _
      _ ≤ _ := by linarith

lemma parts (p d : ℕ → ℤ) : ∀ n : ℕ, Bias n p d =
    p n * d n - p 0 * d 0 - ∑ k ∈ Finset.range n, p (k+1) * (d (k+1) - d k) := by
  intro n
  induction n with
  | zero => simp [Bias]
  | succ n ih =>
    simp only [Bias] at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

lemma parity (n : ℕ) (p : ℕ → ℤ) (hp : Balanced n p) : ∀ j, j ≤ n → (p j + j) % 2 = 0 := by
  intro j
  induction j with
  | zero => intro _; simp [hp.1]
  | succ j ih =>
    intro hj
    have := ih (by omega)
    rcases hp.2.2 j (by omega) with h | h <;> rw [h] <;> push_cast <;> omega

lemma limit_shift (m : ℕ) (b : ℕ → ℤ) : Limit (2*m) b =
    ∑ k ∈ Finset.range (2*m), if (k+1)%2=1 then b (k+1) else 0 := by
  have h1 : Limit (2*m+1) b = Limit (2*m) b := by
    simp only [Limit, Finset.sum_range_succ]
    have : (2*m) % 2 ≠ 1 := by omega
    simp [this]
  rw [← h1]; simp only [Limit]; rw [Finset.sum_range_succ']; simp

end DSSol

open DSSol in
theorem solution (m : ℕ) (b : ℕ → ℤ) (hb : ∀ i, 0 ≤ b i) (D : ℤ) :
    (∃ p : ℕ → ℤ, Balanced (2*m) p ∧
      ∀ d, Allowed (2*m) b d → |Bias (2*m) p d| ≤ D) ↔
    Limit (2*m) b ≤ D := by
  constructor
  · rintro ⟨p, hp, hD⟩
    let c : ℕ → ℤ := fun k => if 0 ≤ p k then -b k else b k
    let d : ℕ → ℤ := fun i => ∑ k ∈ Finset.range i, c (k+1)
    have hd : ∀ k, d (k+1) - d k = c (k+1) := by
      intro k; simp only [d, Finset.sum_range_succ]; ring
    have hA : Allowed (2*m) b d := by
      intro i hi
      cases i with
      | zero => simp [hb 0]
      | succ j =>
        simp only [Nat.add_sub_cancel, hd j, c]
        split_ifs <;> simp [abs_of_nonneg (hb _)]
    have hB := hD d hA
    rw [parts p d, hp.1, hp.2.1] at hB
    simp only [hd, zero_mul, sub_zero, zero_sub, abs_neg] at hB
    have hpar := parity (2*m) p hp
    have key : Limit (2*m) b ≤ ∑ k ∈ Finset.range (2*m), -(p (k+1) * c (k+1)) := by
      rw [limit_shift]
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_range] at hk
      have hk' := hpar (k+1) (by omega)
      have hbk := hb (k+1)
      simp only [c]
      push_cast at hk'
      by_cases ho : (k+1) % 2 = 1 <;> by_cases hp0 : 0 ≤ p (k+1) <;> simp only [ho, hp0, if_true, if_false]
      · have hodd : ((k:ℤ)+1) % 2 = 1 := by omega
        have : 1 ≤ p (k+1) := by omega
        nlinarith
      · have hodd : ((k:ℤ)+1) % 2 = 1 := by omega
        have : p (k+1) ≤ -1 := by omega
        nlinarith
      · nlinarith
      · nlinarith
    rw [Finset.sum_neg_distrib] at key
    have : |∑ k ∈ Finset.range (2*m), p (k+1) * c (k+1)| ≥ -∑ k ∈ Finset.range (2*m), p (k+1) * c (k+1) := by
      have := neg_abs_le (∑ k ∈ Finset.range (2*m), p (k+1) * c (k+1)); linarith
    linarith
  · intro h
    refine ⟨fun i => ((i % 2 : ℕ) : ℤ), ⟨by simp, by simp [Nat.mul_mod_right], ?_⟩, ?_⟩
    · intro i _
      dsimp only
      have : i % 2 = 0 ∨ i % 2 = 1 := by omega
      rcases this with h0 | h0
      · left; rw [h0, show (i+1) % 2 = 1 by omega]; simp
      · right; rw [h0, show (i+1) % 2 = 0 by omega]; simp
    · intro d hd
      exact (upper b d m hd).trans h
