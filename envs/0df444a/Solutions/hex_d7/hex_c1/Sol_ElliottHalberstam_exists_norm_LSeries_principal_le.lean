-- Prove2me | solution 1 for ElliottHalberstam.exists_norm_LSeries_principal_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:10.395775+00:00
-- url     : https://prove2.me/submissions/bb556a3b-d7e3-4b8f-b322-aec10a5921ae

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds
import Theorems.hex_d0.hex_b0.Thm_ElliottHalberstam_exists_norm_LSeries_periodic_le
import Theorems.hex_5d.hex_74.Thm_ElliottHalberstam_norm_LSeries_one_le

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (s : ℂ), 1 < s.re →
      ‖LSeries (fun n ↦ (1 : DirichletCharacter ℂ q) (n : ZMod q)) s‖
        ≤ 2 / ‖s - 1‖ + C * (1 + Real.log (q * ‖s‖)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_LSeries_periodic_le 0
  refine ⟨C + 6, by positivity, fun q _ s hs ↦ ?_⟩
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hs; simp at hs
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  set m : ℝ := (Nat.totient q : ℝ) / q with hm
  have hm0 : 0 ≤ m := by positivity
  have hm1 : m ≤ 1 := by
    rw [hm, div_le_one hq0]; exact_mod_cast Nat.totient_le q
  set f : ZMod q → ℂ := fun i ↦ (1 : DirichletCharacter ℂ q) i - (m : ℂ) with hf
  have hf0 : ∑ i, f i = 0 := by
    classical
    rw [hf, sum_sub_distrib, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, hm]
    have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    push_cast
    field_simp
    ring
  have hf1 : ∀ i, ‖f i‖ ≤ 1 := by
    intro i
    by_cases hi : IsUnit i
    · rw [hf]; simp only; rw [MulChar.one_apply hi, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    · rw [hf]; simp only; rw [MulChar.map_nonunit _ hi, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hm0]; exact hm1
  have hA := h q f hf0 hf1 s hs.le
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, pow_one] at hA
  have hZ := norm_LSeries_one_le hs.le hs1
  have hsumf : LSeriesSummable (fun n : ℕ ↦ f (n : ZMod q)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ hf1 _) hs
  have hsum1 : LSeriesSummable (1 : ℕ → ℂ) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ by simp) hs
  have hdecomp : (fun n : ℕ ↦ (1 : DirichletCharacter ℂ q) (n : ZMod q))
      = (fun n : ℕ ↦ f (n : ZMod q)) + (m : ℂ) • (1 : ℕ → ℂ) := by
    funext n; simp [hf]
  rw [hdecomp, LSeries_add hsumf (hsum1.smul _), LSeries_smul]
  have hlogq : Real.log ‖s‖ ≤ Real.log (q * ‖s‖) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlog0 := Real.log_nonneg hsn
  have hs10 : 0 ≤ 2 / ‖s - 1‖ := by positivity
  have hmZ : ‖(m : ℂ) * LSeries 1 s‖ ≤ 2 / ‖s - 1‖ + 6 * (1 + Real.log ‖s‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm0]
    have : m * ‖LSeries 1 s‖ ≤ 1 * ‖LSeries 1 s‖ :=
      mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)
    linarith
  refine (norm_add_le _ _).trans ?_
  linarith
