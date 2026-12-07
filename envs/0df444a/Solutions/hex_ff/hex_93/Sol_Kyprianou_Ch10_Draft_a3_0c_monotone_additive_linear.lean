-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.a3_0c_monotone_additive_linear
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T07:37:03.331743+00:00
-- url     : https://prove2.me/submissions/81514d70-313e-4153-9546-477021efaf98

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

/-- A3-0c: pure real analysis — a monotone additive `A : ℝ≥0 → ℝ` is linear.
`A(q) = q·A(1)` on `ℚ≥0` (via `ℕ`-division points `m/n`), squeezed to all
of `ℝ≥0` by monotonicity and density of `ℚ` in `ℝ` (`exists_rat_btwn`). -/
theorem solution
    (A : ℝ≥0 → ℝ) (hadd : ∀ x y : ℝ≥0, A (x + y) = A x + A y)
    (hmono : Monotone A) (x : ℝ≥0) :
    A x = (x : ℝ) * A 1 := by
  have hA0 : A 0 = 0 := by
    have h := hadd 0 0
    simp only [add_zero] at h
    linarith
  have hAx_nonneg : 0 ≤ A x := by
    have h := hmono (show (0 : ℝ≥0) ≤ x from bot_le)
    rwa [hA0] at h
  have hA1 : 0 ≤ A 1 := by
    have h := hmono (show (0 : ℝ≥0) ≤ 1 from bot_le)
    rwa [hA0] at h
  have hnsmul : ∀ (n : ℕ) (y : ℝ≥0), A (n • y) = n • A y := by
    intro n y
    induction n with
    | zero => simp [hA0]
    | succ n ih =>
      have e1 : (n + 1) • y = n • y + y := by rw [add_nsmul, one_nsmul]
      have e2 : (n + 1) • A y = n • A y + A y := by rw [add_nsmul, one_nsmul]
      rw [e1, e2, hadd, ih]
  have hNat : ∀ n : ℕ, A (n : ℝ≥0) = (n : ℝ) * A 1 := by
    intro n
    have h := hnsmul n (1 : ℝ≥0)
    rwa [nsmul_eq_mul, mul_one, nsmul_eq_mul] at h
  have hRatNN : ∀ m n : ℕ, n ≠ 0 → A ((m : ℝ≥0) / n) = ((m : ℝ) / (n : ℝ)) * A 1 := by
    intro m n hn
    have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have h2 : n • ((m : ℝ≥0) / n) = (m : ℝ≥0) := by
      rw [nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hn0]
    have h1 := hnsmul n ((m : ℝ≥0) / n)
    rw [h2, hNat m, nsmul_eq_mul] at h1
    push_cast at h1
    rw [div_mul_eq_mul_div₀, eq_comm, div_eq_iff hnR, mul_comm (A _) (n : ℝ)]
    exact h1
  -- the rational point attached to a nonnegative rational `q`
  have hpt : ∀ q : ℚ, 0 ≤ (q : ℝ) →
      A (((q.num.natAbs : ℕ) : ℝ≥0) / (q.den : ℝ≥0)) = (q : ℝ) * A 1 ∧
      ((((q.num.natAbs : ℕ) : ℝ≥0) / (q.den : ℝ≥0) : ℝ≥0) : ℝ) = (q : ℝ) := by
    intro q hq0
    have hnum : 0 ≤ q.num := by
      rw [Rat.cast_def] at hq0
      rw [div_nonneg_iff] at hq0
      rcases hq0 with ⟨h, -⟩ | ⟨h, h2⟩
      · exact_mod_cast h
      · have hd : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
        linarith
    have hmR : ((q.num.natAbs : ℕ) : ℝ) = (q.num : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum]
    have hcastR : ((q.num.natAbs : ℕ) : ℝ) / ((q.den : ℕ) : ℝ) = (q : ℝ) := by
      rw [hmR, Rat.cast_def]
    have hcast : ((((q.num.natAbs : ℕ) : ℝ≥0) / (q.den : ℝ≥0) : ℝ≥0) : ℝ) = (q : ℝ) := by
      push_cast
      exact hcastR
    refine ⟨?_, hcast⟩
    rw [hRatNN _ _ q.den_ne_zero, hcastR]
  have hle_of_rat : ∀ q : ℚ, (q : ℝ) ≤ (x : ℝ) → (q : ℝ) * A 1 ≤ A x := by
    intro q hq
    by_cases hq0 : 0 ≤ (q : ℝ)
    · obtain ⟨hptA, hptC⟩ := hpt q hq0
      have hle : ((q.num.natAbs : ℕ) : ℝ≥0) / (q.den : ℝ≥0) ≤ x := by
        rw [← NNReal.coe_le_coe, hptC]
        exact hq
      calc (q : ℝ) * A 1
          = A (((q.num.natAbs : ℕ) : ℝ≥0) / (q.den : ℝ≥0)) := hptA.symm
        _ ≤ A x := hmono hle
    · push_neg at hq0
      have h1 : (q : ℝ) * A 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq0.le hA1
      linarith [hAx_nonneg]
  have hge_of_rat : ∀ q : ℚ, (x : ℝ) ≤ (q : ℝ) → A x ≤ (q : ℝ) * A 1 := by
    intro q hq
    have hq0 : 0 ≤ (q : ℝ) := le_trans x.2 hq
    obtain ⟨hptA, hptC⟩ := hpt q hq0
    have hge : x ≤ ((q.num.natAbs : ℕ) : ℝ≥0) / (q.den : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, hptC]
      exact hq
    calc A x ≤ A (((q.num.natAbs : ℕ) : ℝ≥0) / (q.den : ℝ≥0)) := hmono hge
      _ = (q : ℝ) * A 1 := hptA
  by_cases ha : A 1 = 0
  · have h1 : A x ≤ 0 := by
      obtain ⟨q, hq1, -⟩ := exists_rat_btwn (show (x : ℝ) < (x : ℝ) + 1 by linarith)
      have h := hge_of_rat q hq1.le
      rw [ha, mul_zero] at h
      exact h
    have hx0 : A x = 0 := le_antisymm h1 hAx_nonneg
    rw [hx0, ha, mul_zero]
  · have ha' : 0 < A 1 := lt_of_le_of_ne hA1 (Ne.symm ha)
    have hle : (x : ℝ) * A 1 ≤ A x := by
      by_contra h
      push_neg at h
      have hlt : A x / A 1 < (x : ℝ) := by
        rw [div_lt_iff₀ ha']
        exact h
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have h1 := hle_of_rat q hq2.le
      have h2 : A x < (q : ℝ) * A 1 := by
        have hmul := mul_lt_mul_of_pos_right hq1 ha'
        rwa [div_mul_cancel₀ _ ha'.ne'] at hmul
      linarith
    have hge : A x ≤ (x : ℝ) * A 1 := by
      by_contra h
      push_neg at h
      have hlt : (x : ℝ) < A x / A 1 := by
        rw [lt_div_iff₀ ha']
        exact h
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have h1 := hge_of_rat q hq1.le
      have h2 : (q : ℝ) * A 1 < A x := by
        have hmul := mul_lt_mul_of_pos_right hq2 ha'
        rwa [div_mul_cancel₀ _ ha'.ne'] at hmul
      linarith
    exact le_antisymm hge hle
