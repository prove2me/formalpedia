-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppB.normalized_piece_mass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:44:20.397499+00:00
-- url     : https://prove2.me/submissions/91df164d-3a40-4af3-b521-04bd9014e16c

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {α : Type} (Z : Finset α) (deg : α → ℕ) (n M d : ℕ) (hn : 1 ≤ n)
    (hM : 18 * n < M) (hZ : Z.card = d) (hd : 1 ≤ d)
    -- the piece's indegrees total at most 9d (a block piece has at most 2d, the base piece < 9d)
    (hdeg : Z.sum deg ≤ 9 * d) :
    -- with normalized masses a(v) = 1 + ⌈n deg⁻(v) / M⌉:
    ((Z.sum fun v => 1 + ⌈(n : ℝ) * deg v / M⌉₊ : ℕ) : ℝ) ≤
        2 * d + (n : ℝ) / M * (Z.sum deg : ℕ) ∧
    (Z.sum fun v => 1 + ⌈(n : ℝ) * deg v / M⌉₊) < 3 * d := by
  have hMpos : (0 : ℝ) < M := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ((Z.sum fun v => 1 + ⌈(n : ℝ) * deg v / M⌉₊ : ℕ) : ℝ) ≤
      2 * d + (n : ℝ) / M * (Z.sum deg : ℕ) := by
    push_cast
    rw [sum_add_distrib, sum_const, hZ, mul_sum]
    have : ∀ v ∈ Z, (⌈(n : ℝ) * deg v / M⌉₊ : ℝ) ≤ 1 + (n : ℝ) / M * deg v := by
      intro v _
      have hx : 0 ≤ (n : ℝ) * deg v / M := by positivity
      have := Nat.ceil_lt_add_one hx
      rw [div_mul_eq_mul_div]
      linarith
    have hs := sum_le_sum this
    rw [sum_add_distrib, sum_const, hZ] at hs
    simp only [nsmul_eq_mul, mul_one] at hs ⊢
    linarith
  refine ⟨h1, ?_⟩
  -- (n/M) Σ deg ≤ 9 d n / M < d/2
  have h2 : (n : ℝ) / M * (Z.sum deg : ℕ) < d := by
    have hdegR : ((Z.sum deg : ℕ) : ℝ) ≤ 9 * d := by exact_mod_cast hdeg
    have hMR : 18 * (n : ℝ) < M := by exact_mod_cast hM
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_mul_eq_mul_div, div_lt_iff₀ hMpos]
    nlinarith
  have : ((Z.sum fun v => 1 + ⌈(n : ℝ) * deg v / M⌉₊ : ℕ) : ℝ) < 3 * d := by linarith
  exact_mod_cast this
