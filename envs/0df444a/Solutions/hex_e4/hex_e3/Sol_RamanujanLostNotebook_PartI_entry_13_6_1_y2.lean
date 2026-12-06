-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_13_6_1_y2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:24:33.559133+00:00
-- url     : https://prove2.me/submissions/36f6c46a-270d-44bd-bcff-2f1e429f3592

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_1d.hex_04.Def_RamanujanLostNotebook_PartI_ch13_ch13Rec
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_bb.hex_c3.Def_RamanujanLostNotebook_PartI_ch13_ch13YVec
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_13_6_1_y2`

Title: Explicit recursive coefficient y2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Entry 13.6.1, p. 285, eq. (13.1.3).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

/- The reflection n ↦ -m-n preserves the regularized exponent, including
   its Int.toNat conversion. Only the parity and falling factorial change. -/
private def y2Reflect (m : ℤ) : ℤ ≃ ℤ where
  toFun := fun n => -m - n
  invFun := fun n => -m - n
  left_inv := by
    intro n
    change -m - (-m - n) = n
    omega
  right_inv := by
    intro n
    change -m - (-m - n) = n
    omega

private theorem y2_reflect_exp (m n : ℤ) (e : ℕ) :
    ((-m - n) * (-m - n) + m * (-m - n) + (e : ℤ)).toNat =
      (n * n + m * n + (e : ℤ)).toNat := by
  congr 1
  ring

private theorem y2_sign_neg (n : ℤ) :
    (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
  rw [zpow_neg, ← inv_zpow]
  norm_num

private theorem y2_sign_reflect (m n : ℤ) :
    (-1 : ℂ) ^ (-m - n) = (-1 : ℂ) ^ (-m) * (-1 : ℂ) ^ n := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), y2_sign_neg n]

private theorem y2_falling_zero (n : ℤ) : ch13Falling n 0 = 1 := by
  simp [ch13Falling]

private theorem y2_falling_one (n : ℤ) :
    ch13Falling n 1 = (n : ℂ) := by
  simp [ch13Falling]

private theorem y2_falling_two (n : ℤ) :
    ch13Falling n 2 = (n : ℂ) * ((n : ℂ) - 1) := by
  norm_num [ch13Falling, Finset.prod_range_succ, Int.cast_sub]

private noncomputable def y2Term (q : ℂ) (m : ℤ) (k e : ℕ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * ch13Falling n k *
    q ^ (n * n + m * n + (e : ℤ)).toNat

/-- An eventual polynomial times geometric majorant on either half of ℤ. -/
private theorem y2_term_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℤ) (hm0 : 0 ≤ m) (hm3 : m ≤ 3) (k e : ℕ) (hk : k ≤ 2)
    (N : ℕ) (hN : 4 ≤ N) (n : ℤ)
    (hn : n = (N : ℤ) ∨ n = -(N : ℤ)) :
    ‖y2Term (q : ℂ) m k e n‖ ≤ 2 * ((N : ℝ) ^ 2 * q ^ N) := by
  have hNI : (4 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hNI0 : (0 : ℤ) ≤ (N : ℤ) := by positivity
  have hEI : (0 : ℤ) ≤ (e : ℤ) := by positivity
  have hA : 0 ≤ (N : ℤ) * ((N : ℤ) - 4) :=
    mul_nonneg hNI0 (sub_nonneg.mpr hNI)
  have hB : 0 ≤ (N : ℤ) * (3 - m) :=
    mul_nonneg hNI0 (sub_nonneg.mpr hm3)
  have hC : 0 ≤ (N : ℤ) * m := mul_nonneg hNI0 hm0
  have hExpI : (N : ℤ) ≤ n * n + m * n + (e : ℤ) := by
    rcases hn with h | h <;> rw [h] <;>
      nlinarith only [hA, hB, hC, hNI0, hEI]
  have hExp : N ≤ (n * n + m * n + (e : ℤ)).toNat := by omega
  have hNR : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNR0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hnNorm : ‖(n : ℂ)‖ = (N : ℝ) := by
    rcases hn with h | h <;> rw [h] <;>
      simp
  have hFall : ‖ch13Falling n k‖ ≤ 2 * (N : ℝ) ^ 2 := by
    have hR : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) :=
      mul_nonneg hNR0 (sub_nonneg.mpr hNR1)
    interval_cases k
    · rw [y2_falling_zero, norm_one]
      nlinarith
    · rw [y2_falling_one, hnNorm]
      nlinarith
    · rw [y2_falling_two, norm_mul, hnNorm]
      have hb : ‖(n : ℂ) - 1‖ ≤ (N : ℝ) + 1 := by
        simpa only [hnNorm, norm_one] using norm_sub_le (n : ℂ) 1
      calc
        (N : ℝ) * ‖(n : ℂ) - 1‖ ≤ (N : ℝ) * ((N : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hb hNR0
        _ ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
  have hPowOne : ∀ d : ℕ, q ^ d ≤ 1 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [pow_succ]
        calc
          q ^ d * q ≤ 1 * q := mul_le_mul_of_nonneg_right ih hq0.le
          _ ≤ 1 := by simpa using hq1.le
  let a := (n * n + m * n + (e : ℤ)).toNat
  have ha : N ≤ a := hExp
  have hEq : a = N + (a - N) := by omega
  have hPow : q ^ a ≤ q ^ N := calc
    q ^ a = q ^ N * q ^ (a - N) := by
      rw [← pow_add]
      exact congrArg (fun b : ℕ => q ^ b) hEq
    _ ≤ q ^ N * 1 := mul_le_mul_of_nonneg_left (hPowOne _) (pow_nonneg hq0.le _)
    _ = q ^ N := mul_one _
  calc
    ‖y2Term (q : ℂ) m k e n‖ = ‖ch13Falling n k‖ * q ^ a := by
      simp [y2Term, a, norm_pow, Real.norm_eq_abs, abs_of_pos hq0]
    _ ≤ (2 * (N : ℝ) ^ 2) * q ^ N :=
      mul_le_mul hFall hPow (pow_nonneg hq0.le _) (by positivity)
    _ = 2 * ((N : ℝ) ^ 2 * q ^ N) := by ring

private theorem y2_term_summable (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℤ) (hm0 : 0 ≤ m) (hm3 : m ≤ 3) (k e : ℕ) (hk : k ≤ 2) :
    Summable (y2Term (q : ℂ) m k e) := by
  have hNorm : ‖q‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hs : Summable (fun N : ℕ => 2 * ((N : ℝ) ^ 2 * q ^ N)) :=
    (summable_pow_mul_geometric_of_norm_lt_one 2 hNorm).mul_left 2
  apply Summable.of_nat_of_neg
  · apply hs.of_norm_bounded_eventually_nat
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with N hN
    exact y2_term_bound q hq0 hq1 m hm0 hm3 k e hk N hN (N : ℤ) (Or.inl rfl)
  · apply hs.of_norm_bounded_eventually_nat
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with N hN
    exact y2_term_bound q hq0 hq1 m hm0 hm3 k e hk N hN (-(N : ℤ)) (Or.inr rfl)

/-- An antisymmetric bilateral series vanishes by reindexing. This also
    holds for the totalized tsum when the summand is not summable. -/
private theorem y2_tsum_reflect_zero (m : ℤ) (f : ℤ → ℂ)
    (hf : ∀ n : ℤ, f (-m - n) = -f n) :
    (∑' n : ℤ, f n) = 0 := by
  have h := (y2Reflect m).tsum_eq f
  change (∑' n : ℤ, f (-m - n)) = (∑' n : ℤ, f n) at h
  simp_rw [hf] at h
  rw [tsum_neg] at h
  linear_combination (-1 / 2 : ℂ) * h

private theorem y2_theta30 (q : ℂ) :
    ch13ThetaScaled 3 0 3 q = 0 := by
  change (∑' n : ℤ, y2Term q 3 0 3 n) = 0
  apply y2_tsum_reflect_zero 3
  intro n
  have hs : (-1 : ℂ) ^ (-(3 : ℤ)) = -1 := by norm_num [zpow_neg]
  simp only [y2Term, y2_sign_reflect, y2_reflect_exp, y2_falling_zero, hs]
  ring

private theorem y2_theta21 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ch13ThetaScaled 2 1 1 (q : ℂ) =
      -ch13ThetaScaled 2 0 1 (q : ℂ) := by
  have h : (∑' n : ℤ, (y2Term (q : ℂ) 2 1 1 n +
      y2Term (q : ℂ) 2 0 1 n)) = 0 := by
    apply y2_tsum_reflect_zero 2
    intro n
    have hs : (-1 : ℂ) ^ (-(2 : ℤ)) = 1 := by norm_num [zpow_neg]
    simp only [y2Term, y2_sign_reflect, y2_reflect_exp, y2_falling_zero,
      y2_falling_one, hs, Int.cast_sub, Int.cast_neg, Int.cast_ofNat]
    ring
  have h1 := y2_term_summable q hq0 hq1 2 (by norm_num) (by norm_num) 1 1 (by norm_num)
  have h0 := y2_term_summable q hq0 hq1 2 (by norm_num) (by norm_num) 0 1 (by norm_num)
  rw [h1.tsum_add h0] at h
  change ch13ThetaScaled 2 1 1 (q : ℂ) +
    ch13ThetaScaled 2 0 1 (q : ℂ) = 0 at h
  linear_combination h

private theorem y2_theta12 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ch13ThetaScaled 1 2 0 (q : ℂ) =
      -2 * ch13ThetaScaled 1 1 0 (q : ℂ) := by
  have h : (∑' n : ℤ, (y2Term (q : ℂ) 1 2 0 n +
      2 * y2Term (q : ℂ) 1 1 0 n)) = 0 := by
    apply y2_tsum_reflect_zero 1
    intro n
    have hs : (-1 : ℂ) ^ (-(1 : ℤ)) = -1 := by norm_num [zpow_neg]
    simp only [y2Term, y2_sign_reflect, y2_reflect_exp, y2_falling_two,
      y2_falling_one, hs, Int.cast_sub, Int.cast_neg, Int.cast_one]
    ring
  have h2 := y2_term_summable q hq0 hq1 1 (by norm_num) (by norm_num) 2 0 (by norm_num)
  have h1 := y2_term_summable q hq0 hq1 1 (by norm_num) (by norm_num) 1 0 (by norm_num)
  rw [h2.tsum_add (h1.mul_left 2), tsum_mul_left] at h
  change ch13ThetaScaled 1 2 0 (q : ℂ) +
    2 * ch13ThetaScaled 1 1 0 (q : ℂ) = 0 at h
  linear_combination h

private def y2Part0 : Fin 0 → Fin 1 := fun _ => 0
private def y2Part1 : Fin 1 → Fin 2 := fun _ => 1
private def y2Part20 : Fin 2 → Fin 3 := fun i => if i = 0 then 2 else 0
private def y2Part01 : Fin 2 → Fin 3 := fun i => if i = 0 then 0 else 1

private theorem y2_parts0 : ch13Partitions 0 = {y2Part0} := by
  decide

private theorem y2_parts1 : ch13Partitions 1 = {y2Part1} := by
  decide

private theorem y2_parts2 : ch13Partitions 2 = {y2Part20, y2Part01} := by
  decide

private theorem y2_parts_ne : y2Part20 ≠ y2Part01 := by
  intro h
  have hh := congrArg (fun t : Fin 2 → Fin 3 => (t 0).val) h
  change (2 : ℕ) = 0 at hh
  omega

private theorem y2_poch_zero (q : ℂ) : qPoch q q 0 = 1 := by
  simp [qPoch]

/-- Expand only the two summands of the first triangular recurrence. -/
private theorem y2_rec_one (q : ℂ) (y : ℕ → ℂ) :
    ch13Rec q y 1 =
      -ch13ThetaScaled 2 0 1 q / qPoch q q 1 -
        y 1 * ch13ThetaScaled 1 1 0 q := by
  norm_num [ch13Rec, Finset.sum_range_succ, y2_parts0, y2_parts1, y2Part1,
    Fin.sum_univ_zero, Fin.sum_univ_one, Fin.prod_univ_zero, Fin.prod_univ_one,
    y2_poch_zero, Nat.factorial]
  ring

/-- The partition of 2 consisting of a single part of size 2 contributes zero
    before the newest coefficient has been written. -/
private theorem y2_rec_two (q : ℂ) (y : ℕ → ℂ) (hy : y 2 = 0) :
    ch13Rec q y 2 =
      ch13ThetaScaled 3 0 3 q / qPoch q q 2 +
        y 1 * ch13ThetaScaled 2 1 1 q / qPoch q q 1 +
        y 1 ^ 2 * ch13ThetaScaled 1 2 0 q / 2 := by
  norm_num [ch13Rec, Finset.sum_range_succ, y2_parts0, y2_parts1, y2_parts2,
    Finset.sum_pair, y2_parts_ne, y2Part1, y2Part20, y2Part01,
    Fin.sum_univ_zero, Fin.sum_univ_one, Fin.sum_univ_two,
    Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two,
    y2_poch_zero, Nat.factorial, hy]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    ch13Y (q : ℂ) 2 = 0 := by
  have hq : q < 1 := by linarith
  have h30 := y2_theta30 (q : ℂ)
  have h21 := y2_theta21 q hq0 hq
  have h12 := y2_theta12 q hq0 hq
  have hy2 : ch13YVec (q : ℂ) 1 2 = 0 := by
    simp [ch13YVec]
  have hy1 : ch13YVec (q : ℂ) 1 1 =
      (-ch13ThetaScaled 2 0 1 (q : ℂ) / qPoch (q : ℂ) (q : ℂ) 1) /
        ch13ThetaScaled 1 1 0 (q : ℂ) := by
    simp [ch13YVec, y2_rec_one]
  change ch13YVec (q : ℂ) 2 2 = 0
  change ch13Rec (q : ℂ) (ch13YVec (q : ℂ) 1) 2 /
    ch13ThetaScaled 1 1 0 (q : ℂ) = 0
  rw [y2_rec_two _ _ hy2, h30, h21, h12, hy1]
  by_cases hD : ch13ThetaScaled 1 1 0 (q : ℂ) = 0
  · simp [hD]
  by_cases hP : qPoch (q : ℂ) (q : ℂ) 1 = 0
  · simp [hP]
  simp only [zero_div, zero_add]
  field_simp [hD, hP] <;> ring
