-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppA.construction_sizes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:56:09.757231+00:00
-- url     : https://prove2.me/submissions/85946774-c366-4998-904c-86a78813625d

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (d n k b c F m : ℕ) (hd : 512 ≤ d) (h64 : 64 ∣ d) (hn : n = d ^ 2)
    (hk : k = d / 4) (hb : b = d - 1) (hc : c = 64) (hF : F = n - (k * b + 1 + c + 18 * d))
    (hm : 128 * F ≤ m) :
    -- |S| = k b = (n - √n)/4
    4 * (k * b) = n - d ∧
    -- the fillers are at least 2n/3 of the vertices, and the private supporters fit
    2 * n ≤ 3 * F ∧ (d / 64) * (16 * d) = n / 4 ∧ n / 4 ≤ F ∧
    -- d/64 private pairs with sixteen disjoint groups each force d/4 probes
    16 * (d / 64) = d / 4 ∧
    -- indegree-plus-one mass of a cluster
    (c + 2) * b + c < 67 * d ∧
    -- the weighted separator threshold exceeds 85 d
    85 * d < ⌈((m + n : ℕ) : ℝ) * d / n⌉₊ := by
  obtain ⟨t, rfl⟩ := h64
  subst hn hk hb hc
  have ht : 8 ≤ t := by omega
  have e1 : 64 * t / 4 = 16 * t := by omega
  have e2 : 64 * t / 64 = t := by omega
  have e3 : (64 * t) ^ 2 / 4 = 1024 * t ^ 2 := by
    rw [show (64 * t) ^ 2 = 4 * (1024 * t ^ 2) by ring]; omega
  rw [e1] at hF
  have hkb : 16 * t * (64 * t - 1) = 1024 * t ^ 2 - 16 * t := by
    rw [Nat.mul_sub]; ring_nf
  have hsq : (64 * t) ^ 2 = 4096 * t ^ 2 := by ring
  have htt : 8 * t ≤ t ^ 2 := by nlinarith
  rw [hkb, hsq] at hF
  have hF' : 3 * F ≥ 2 * (4096 * t ^ 2) := by
    rw [hF]
    have : 1024 * t ^ 2 - 16 * t + 1 + 64 + 18 * (64 * t) ≤ 4096 * t ^ 2 := by
      have : 16 * t ≤ 1024 * t ^ 2 := by nlinarith
      omega
    have h2 : 1024 * t ^ 2 - 16 * t + 1 + 64 + 18 * (64 * t) + 1366 * t ^ 2 ≤ 4096 * t ^ 2 := by
      have : 16 * t ≤ 1024 * t ^ 2 := by nlinarith
      have : 1152 * t + 65 ≤ 1706 * t ^ 2 := by nlinarith
      omega
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, hkb, hsq]
    have : 16 * t ≤ 1024 * t ^ 2 := by nlinarith
    omega
  · rw [hsq]; omega
  · rw [e2, e3]; ring
  · rw [e3]; omega
  · rw [e1, e2]
  · have : 1 ≤ 64 * t := by omega
    zify [this]
    push_cast; nlinarith
  · -- M = m + n ≥ 128 F + n ≥ (256/3 + 1) n > 86 n
    have hnpos : (0 : ℝ) < ((64 * t) ^ 2 : ℕ) := by positivity
    have hM : 86 * ((64 * t) ^ 2) < m + (64 * t) ^ 2 := by
      rw [hsq]; nlinarith
    have hMR : (86 : ℝ) * (((64 * t) ^ 2 : ℕ) : ℝ) < ((m + (64 * t) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hM
    have hlt : (85 * (64 * t) : ℝ) <
        ((m + (64 * t) ^ 2 : ℕ) : ℝ) * ((64 * t : ℕ) : ℝ) / (((64 * t) ^ 2 : ℕ) : ℝ) := by
      rw [lt_div_iff₀ hnpos]
      have hd0 : (0 : ℝ) < ((64 * t : ℕ) : ℝ) := by positivity
      push_cast at hMR ⊢
      have h64 : (0 : ℝ) < 64 * (t : ℝ) := by positivity
      have hx := mul_lt_mul_of_pos_right hMR h64
      have hy : (0 : ℝ) ≤ (64 * (t : ℝ)) ^ 2 * (64 * (t : ℝ)) := by positivity
      nlinarith
    have := Nat.lt_ceil.mpr (by exact_mod_cast hlt :
      ((85 * (64 * t) : ℕ) : ℝ) < ((m + (64 * t) ^ 2 : ℕ) : ℝ) * ((64 * t : ℕ) : ℝ) /
        (((64 * t) ^ 2 : ℕ) : ℝ))
    simpa using this
