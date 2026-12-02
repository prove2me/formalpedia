-- Prove2me | solution 1 for RandLatEnum.eq_7_5_area
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:17:02.882157+00:00
-- url     : https://prove2.me/submissions/f227be28-423b-4f5c-a9f7-67a4d64029d0

import Mathlib
import Definitions.hex_e9.hex_04.Def_RandLatEnum_gC
import Definitions.hex_58.hex_6c.Def_RandLatEnum_uC
import Definitions.hex_5e.hex_dc.Def_RandLatEnum_areaA
import Definitions.hex_70.hex_88.Def_RandLatEnum_cFlat

section
namespace RandLatEnum.Dev.Area

theorem c_lt_quarter {c : ℝ} (hc : c < cFlat) : 4 * c < 1 := by
  unfold cFlat at hc
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem gC_cont (c : ℝ) : Continuous (gC c) := by
  have hu : Continuous (uC c) := by unfold uC; fun_prop
  have h1 : Continuous (fun x => (uC c x / (2 * c)) * Real.log (uC c x / (2 * c))) :=
    Real.continuous_mul_log.comp (hu.div_const _)
  by_cases hc : c = 0
  · subst hc
    have : gC 0 = fun x => uC 0 x / 2 * (1 - Real.log (uC 0 x / (2 * 0))) := rfl
    rw [this]; simp; fun_prop
  · have : gC c = fun x => uC c x / 2 - c * ((uC c x / (2 * c)) * Real.log (uC c x / (2 * c))) := by
      funext x; unfold gC; field_simp
    rw [this]; exact (hu.div_const 2).sub (continuous_const.mul h1)

theorem gC_symm (c x : ℝ) : gC c (1 - x) = gC c x := by
  unfold gC uC
  rw [show 1 - (1 - x) = x by ring, min_comm x (1 - x)]

theorem gC_plateau {c : ℝ} (hc : 0 < c) {x : ℝ} (h1 : 2 * c ≤ x) (h2 : x ≤ 1 - 2 * c) :
    gC c x = c := by
  have : uC c x = 2 * c := by
    unfold uC
    rw [min_eq_right]
    exact le_min h1 (by linarith)
  unfold gC; rw [this]
  have : (2 * c) / (2 * c) = 1 := div_self (by positivity)
  rw [this]; simp

theorem gC_left {c : ℝ} (hc : 0 < c) (h4 : 4 * c < 1) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2 * c) :
    gC c x = x / 2 * (1 - Real.log (x / (2 * c))) := by
  have : uC c x = x := by
    unfold uC
    have : min x (1 - x) = x := min_eq_left (by linarith)
    rw [this, min_eq_left h1]
  unfold gC; rw [this]

theorem left_integral {c : ℝ} (hc : 0 < c) (h4 : 4 * c < 1) :
    ∫ x in (0 : ℝ)..(2 * c), gC c x = 3 * (2 * c) ^ 2 / 8 := by
  let F : ℝ → ℝ := fun x => 3 * x ^ 2 / 8 - x ^ 2 * Real.log (x / (2 * c)) / 4
  have hFc : Continuous F := by
    have h : Continuous (fun x : ℝ => x / (2 * c) * Real.log (x / (2 * c))) :=
      Real.continuous_mul_log.comp (continuous_id.div_const _)
    have e : F = fun x => 3 * x ^ 2 / 8 -
        (2 * c) * x * (x / (2 * c) * Real.log (x / (2 * c))) / 4 := by
      funext x; simp only [F]; field_simp
    rw [e]; fun_prop
  have hder : ∀ x ∈ Set.Ioo (0 : ℝ) (2 * c), HasDerivAt F (gC c x) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    rw [gC_left hc h4 hx0.le hx.2.le]
    have hl : HasDerivAt (fun x => Real.log (x / (2 * c))) (1 / x) x := by
      have h := (Real.hasDerivAt_log (show x / (2 * c) ≠ 0 by positivity)).comp x
        ((hasDerivAt_id x).div_const (2 * c))
      have e : (x / (2 * c))⁻¹ * (1 / (2 * c)) = 1 / x := by field_simp
      rw [e] at h
      exact h
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hF := ((h2.const_mul 3).div_const 8).sub ((h2.mul hl).div_const 4)
    refine HasDerivAt.congr_deriv hF ?_
    field_simp
    ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity : (0 : ℝ) ≤ 2 * c)
    hFc.continuousOn hder ((gC_cont c).intervalIntegrable _ _)
  rw [this]
  simp only [F]
  have : (2 * c) / (2 * c) = 1 := div_self (by positivity)
  simp [this]

theorem right_integral {c : ℝ} (hc : 0 < c) (h4 : 4 * c < 1) :
    ∫ x in (1 - 2 * c)..(1 : ℝ), gC c x = 3 * (2 * c) ^ 2 / 8 := by
  rw [← left_integral hc h4]
  have := intervalIntegral.integral_comp_sub_left (fun x => gC c x) (a := 0) (b := 2 * c) 1
  simp only [gC_symm] at this
  rw [this]; simp


theorem area_eq {c : ℝ} (hc : 0 < c) (h4 : 4 * c < 1) :
    areaA (gC c) = c * (1 - 4 * c) + 3 * c ^ 2 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (gC c) MeasureTheory.volume a b :=
    fun a b => (gC_cont c).intervalIntegrable _ _
  have hmid : ∫ x in (2 * c)..(1 - 2 * c), gC c x = c * (1 - 4 * c) := by
    have : ∫ x in (2 * c)..(1 - 2 * c), gC c x = ∫ x in (2 * c)..(1 - 2 * c), c := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact gC_plateau hc hx.1 hx.2
    rw [this]; simp; ring
  unfold areaA
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (2 * c)) (hi (2 * c) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (2 * c) (1 - 2 * c)) (hi (1 - 2 * c) 1),
    left_integral hc h4, hmid, right_integral hc h4]
  ring

theorem lt_eighth {c : ℝ} (hc : 0 < c) (hc' : c < cFlat) : c - c ^ 2 < 1 / 8 := by
  unfold cFlat at hc'
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp := mul_pos_of_neg_of_neg (show c - (2 - Real.sqrt 2) / 4 < 0 by linarith)
    (show c - (2 + Real.sqrt 2) / 4 < 0 by linarith)
  nlinarith

end RandLatEnum.Dev.Area

namespace RandLatEnum

theorem chk_eq_7_5_area (c : ℝ) (hc0 : 0 < c) (hc : c < cFlat) :
    (∀ x : ℝ, 2 * c ≤ x → x ≤ 1 - 2 * c → gC c x = c) ∧
    (∫ x in (0 : ℝ)..(2 * c), gC c x) = 3 * (2 * c) ^ 2 / 8 ∧
    (∫ x in (1 - 2 * c)..(1 : ℝ), gC c x) = 3 * (2 * c) ^ 2 / 8 ∧
    areaA (gC c) = c * (1 - 4 * c) + 3 * c ^ 2 ∧
    c * (1 - 4 * c) + 3 * c ^ 2 = c - c ^ 2 ∧
    c - c ^ 2 < 1 / 8 ∧
    ∃ ε : ℝ, 0 < ε ∧ areaA (fun x => gC c x + ε) < 1 / 8 := by
  have h4 := Dev.Area.c_lt_quarter hc
  have hlt := Dev.Area.lt_eighth hc0 hc
  refine ⟨fun x h1 h2 => Dev.Area.gC_plateau hc0 h1 h2, Dev.Area.left_integral hc0 h4,
    Dev.Area.right_integral hc0 h4, Dev.Area.area_eq hc0 h4, by ring, hlt, ?_⟩
  refine ⟨(1 / 8 - (c - c ^ 2)) / 2, by linarith, ?_⟩
  have : areaA (fun x => gC c x + (1 / 8 - (c - c ^ 2)) / 2) =
      areaA (gC c) + (1 / 8 - (c - c ^ 2)) / 2 := by
    unfold areaA
    rw [intervalIntegral.integral_add ((Dev.Area.gC_cont c).intervalIntegrable _ _)
      intervalIntegrable_const]
    simp
  rw [this, Dev.Area.area_eq hc0 h4]
  nlinarith

end RandLatEnum
end

theorem solution : type_of% @RandLatEnum.chk_eq_7_5_area := @RandLatEnum.chk_eq_7_5_area
