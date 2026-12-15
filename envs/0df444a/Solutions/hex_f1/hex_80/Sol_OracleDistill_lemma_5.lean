-- Prove2me | solution 1 for OracleDistill.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:16:19.241927+00:00
-- url     : https://prove2.me/submissions/2095f3e8-8f8a-4d50-bc88-d27377d8ac09

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder
open OracleDistill

attribute [local instance] Classical.propDecidable

lemma od5_part1 (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    0 ≤ H2 y - H2 x ∧ H2 y - H2 x ≤ (y - x) * Real.logb 2 ((1 - x) / x) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmono : Real.binEntropy x ≤ Real.binEntropy y := by
    apply Real.binEntropy_strictMonoOn.monotoneOn
    · constructor <;> linarith
    · constructor <;> linarith
    · exact hxy
  have hup : Real.binEntropy y - Real.binEntropy x ≤ (y - x) * Real.log ((1 - x) / x) := by
    rcases eq_or_lt_of_le hxy with h | h
    · subst h; simp
    · have hd : HasDerivAt Real.binEntropy (Real.log (1 - x) - Real.log x) x :=
        Real.hasDerivAt_binEntropy (by linarith) (by linarith)
      have := Real.strictConcave_binEntropy.concaveOn.slope_le_of_hasDerivAt
        (x := x) (y := y) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h hd
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      rw [Real.log_div (by linarith) (by linarith)]
      linarith
  unfold H2 Real.logb
  constructor
  · rw [← sub_div]; exact div_nonneg (by linarith) hl2.le
  · rw [← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hup hl2.le

theorem solution :
    (∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 / 2 →
      0 ≤ H2 y - H2 x ∧ H2 y - H2 x ≤ (y - x) * Real.logb 2 ((1 - x) / x)) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 / 4 → ∀ n : ℕ, 2 / α ≤ (n : ℝ) →
      (2 : ℝ) ^ ((n : ℝ) * (H2 (2 * α) - H2 (2 * (Nat.floor (α * n) : ℝ) / n))) ≤
        ((1 - α) / α) ^ 2) := by
  refine ⟨od5_part1, ?_⟩
  intro α hα hα4 n hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hαn : 2 ≤ α * n := by
    rw [div_le_iff₀ hα] at hn; linarith
  set r : ℝ := (Nat.floor (α * n) : ℝ) with hr
  have hr1 : r ≤ α * n := Nat.floor_le (by positivity)
  have hr2 : α * n < r + 1 := Nat.lt_floor_add_one _
  set x : ℝ := 2 * r / n with hxdef
  have hxα : α ≤ x := by
    rw [hxdef, le_div_iff₀ hn0]; linarith
  have hxy : x ≤ 2 * α := by
    rw [hxdef, div_le_iff₀ hn0]; linarith
  have hx0 : 0 < x := lt_of_lt_of_le hα hxα
  obtain ⟨-, h1⟩ := od5_part1 x (2 * α) hx0 hxy (by linarith)
  have hL0 : 0 ≤ Real.logb 2 ((1 - x) / x) := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hx0]; linarith
  have hLle : Real.logb 2 ((1 - x) / x) ≤ Real.logb 2 ((1 - α) / α) := by
    apply Real.logb_le_logb_of_le (by norm_num)
    · apply div_pos <;> linarith
    · rw [div_le_div_iff₀ hx0 hα]; nlinarith
  have hny : (n : ℝ) * (2 * α - x) ≤ 2 := by
    rw [hxdef, mul_sub, mul_div_cancel₀ _ hn0.ne']; linarith
  have hny0 : 0 ≤ (n : ℝ) * (2 * α - x) := mul_nonneg hn0.le (by linarith)
  have hc : 0 < (1 - α) / α := by apply div_pos <;> linarith
  have hexp : (n : ℝ) * (H2 (2 * α) - H2 x) ≤ 2 * Real.logb 2 ((1 - α) / α) := by
    calc (n : ℝ) * (H2 (2 * α) - H2 x)
        ≤ n * ((2 * α - x) * Real.logb 2 ((1 - x) / x)) :=
          mul_le_mul_of_nonneg_left h1 hn0.le
      _ = (n * (2 * α - x)) * Real.logb 2 ((1 - x) / x) := by ring
      _ ≤ 2 * Real.logb 2 ((1 - α) / α) :=
          mul_le_mul hny hLle hL0 (by norm_num)
  calc (2 : ℝ) ^ ((n : ℝ) * (H2 (2 * α) - H2 x))
      ≤ (2 : ℝ) ^ (2 * Real.logb 2 ((1 - α) / α)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((1 - α) / α) ^ 2 := by
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hc]
        norm_num
