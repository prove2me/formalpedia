-- Prove2me | solution 1 for ThreePrimes.exists_norm_LSeries_vmSubLog_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:27:16.547604+00:00
-- url     : https://prove2.me/submissions/fa1555d9-00ea-4f40-bce3-00f41fce8d4f

import Mathlib
import Definitions.hex_15.hex_b0.Def_TP_ThreePrimes_MajorArcs
import Definitions.hex_a5.hex_da.Def_TP_ThreePrimes_ZetaDBound
import Theorems.hex_ea.hex_4a.Thm_ElliottHalberstam_LSeriesSummable_vmLog
import Theorems.hex_99.hex_4c.Thm_ThreePrimes_exists_norm_LSeries_vmSub_le_of_im_le
import Theorems.hex_8b.hex_f5.Thm_ThreePrimes_exists_norm_LSeries_logPow_le
import Theorems.hex_2e.hex_84.Thm_ThreePrimes_exists_norm_LSeries_vmLog_one_le

section
open Finset LSeries Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- `(log)^j f` in closed form. -/
theorem logMul_iterate_apply (f : ℕ → ℂ) (j n : ℕ) :
    logMul^[j] f n = ((Real.log n : ℝ) : ℂ) ^ j * f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', logMul, ih, Complex.natCast_log, pow_succ]; ring

end ElliottHalberstam
end

section
open Finset Filter Topology

namespace ThreePrimes

open ElliottHalberstam

theorem LSeriesSummable_logPow (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s := by
  have h : (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) = LSeries.logMul^[j] (1 : ℕ → ℂ) := by
    funext n; rw [logMul_iterate_apply]; simp
  rw [h]
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
  rw [LSeries.absicssaOfAbsConv_logPowMul, LSeries.abscissaOfAbsConv_one]
  exact_mod_cast hs

end ThreePrimes
end

section
open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

open ElliottHalberstam

theorem one_char_apply (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton _)

theorem LSeriesSummable_vmLog_one (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s := by
  refine (LSeriesSummable_congr s fun {n} _ ↦ ?_).1 (LSeriesSummable_vmLog k (1 : DirichletCharacter ℂ 1) hs)
  rw [vmLog, one_char_apply, one_mul]

theorem LSeries_vmSubLog_eq (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (vmSubLog k) s = LSeries (fun n : ℕ ↦ (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s -
      LSeries (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ k) s := by
  rw [← LSeries_sub (LSeriesSummable_vmLog_one k hs) (LSeriesSummable_logPow k hs)]
  congr 1; funext n; simp only [Pi.sub_apply, vmSubLog]; ring

end ThreePrimes
end

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam
theorem solution (k : ℕ) :
    ∃ M > (0 : ℝ), ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      ‖LSeries (vmSubLog k) s‖
        ≤ M * ((1 + Real.log ((k + 1 : ℕ) + ‖s‖)) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ))) ^ (k + 1) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_LSeries_vmSub_le_of_im_le k 1
  obtain ⟨M₁, hM₁, h₁⟩ := exists_norm_LSeries_vmLog_one_le k
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_LSeries_logPow_le k
  refine ⟨|C₀| + M₁ + C₂, by have := abs_nonneg C₀; linarith, fun s hs hs2 ↦ ?_⟩
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hx : 0 < s.re - 1 := by linarith
  have hx1 : s.re - 1 ≤ 1 := by linarith
  have hk0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlog : Real.log ‖s‖ ≤ Real.log ((k + 1 : ℕ) + ‖s‖) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog0 := Real.log_nonneg hsn
  set T : ℝ := (1 + Real.log ((k + 1 : ℕ) + ‖s‖)) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ)) with hT
  have hX1 : 1 ≤ (s.re - 1) ^ (-(3 / 4 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (by norm_num)
  have hT1 : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hX1
  have hTp : 1 ≤ T ^ (k + 1) := one_le_pow₀ hT1
  set T' : ℝ := (1 + Real.log ‖s‖) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ)) with hT'
  have hT'T : T' ≤ T := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hT'0 : 0 ≤ T' := by positivity
  rcases le_or_gt |s.im| 1 with him | him
  · have := hC₀ s hs hs2 him
    have e : (fun n : ℕ ↦ ((Λ n : ℂ) - 1) * ((Real.log n : ℝ) : ℂ) ^ k) = vmSubLog k := rfl
    rw [e] at this
    calc _ ≤ |C₀| := this.trans (le_abs_self _)
      _ ≤ (|C₀| + M₁ + C₂) * 1 := by linarith
      _ ≤ (|C₀| + M₁ + C₂) * T ^ (k + 1) := mul_le_mul_of_nonneg_left hTp (by positivity)
  · rw [LSeries_vmSubLog_eq k hs]
    refine (norm_sub_le _ _).trans ?_
    have a1 := h₁ s hs hs2 him.le
    have a2 := h₂ s hs him.le
    have b1 : M₁ * T' ^ (k + 1) ≤ M₁ * T ^ (k + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT'0 hT'T _) hM₁.le
    have b2 : (1 + Real.log ‖s‖) ^ (k + 1) ≤ T ^ (k + 1) := by
      refine pow_le_pow_left₀ (by linarith) ?_ _
      calc 1 + Real.log ‖s‖ ≤ (1 + Real.log ‖s‖) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
        _ ≤ (1 + Real.log ((k + 1 : ℕ) + ‖s‖)) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        _ ≤ T := le_mul_of_one_le_right (pow_nonneg (by linarith) 3) hX1
    have b3 : 0 ≤ |C₀| * T ^ (k + 1) := mul_nonneg (abs_nonneg _) (by linarith)
    calc _ ≤ M₁ * T' ^ (k + 1) + C₂ * (1 + Real.log ‖s‖) ^ (k + 1) := add_le_add a1 a2
      _ ≤ M₁ * T ^ (k + 1) + C₂ * T ^ (k + 1) :=
          add_le_add b1 (mul_le_mul_of_nonneg_left b2 hC₂.le)
      _ ≤ (|C₀| + M₁ + C₂) * T ^ (k + 1) := by nlinarith
