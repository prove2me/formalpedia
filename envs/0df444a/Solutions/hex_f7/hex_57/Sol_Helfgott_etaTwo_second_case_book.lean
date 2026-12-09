-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T03:19:00.895449+00:00
-- url     : https://prove2.me/submissions/55396e55-ba05-46df-b8d9-c2653bb4682a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Theorems.hex_ac.hex_17.Thm_Helfgott_etaTwo_second_case_core_book
open MeasureTheory
open Real
open scoped BigOperators Classical
set_option maxHeartbeats 4000000

open Helfgott

lemma cube_root_facts2 {x : ℝ} (hx : 2.16e20 ≤ x) :
    6e6 ≤ x ^ (1 / 3 : ℝ) ∧ (x ^ (1 / 3 : ℝ)) ^ 3 = x ∧ x ^ (2 / 3 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 ∧
      x ^ (5 / 6 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 * √(x ^ (1 / 3 : ℝ)) := by
  have hx0 : 0 ≤ x := by linarith
  have h3 : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  refine ⟨?_, h3, ?_, ?_⟩
  · have h6 : (6e6 : ℝ) = ((6e6 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h6]
    exact Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0, ← Real.rpow_mul hx0,
      ← Real.rpow_add' hx0 (by norm_num)]
    norm_num

theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) :
    ‖coordinatedExpSum etaTwo z α‖ ≤
      0.276 * z ^ (5 / 6 : ℝ) * Real.log z ^ (3 / 2 : ℝ) +
        1234 * z ^ (2 / 3 : ℝ) * Real.log z := by
  obtain ⟨hT6, hT3, hZ23, hZ56⟩ := cube_root_facts2 hz
  have hz0 : 0 < z := by linarith
  set T : ℝ := z ^ (1 / 3 : ℝ) with hTdef
  have hT3' : T ^ 3 = z := hT3
  have key := etaTwo_second_case_core_book T δ a q α hT6 (by rw [hT3']; exact happrox) hq1 hcop
    (by rw [← hZ23]; exact hqQ) (by rw [hT3', ← hZ23]; exact hδ) (by rw [hTdef] at hqT; exact hqT)
  rw [hT3'] at key
  have hL6 : 0 < Real.log T := by
    have : (1 : ℝ) < T := by linarith
    exact Real.log_pos this
  have hL0 : 0 ≤ Real.log T := hL6.le
  have hlogz : Real.log z = 3 * Real.log T := by
    rw [← hT3', Real.log_pow]; push_cast; ring
  have hrpow3 : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * √3 := by
    rw [show (3 : ℝ) ^ (3 / 2 : ℝ) = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 3)]; norm_num]
    rw [Real.rpow_one, Real.sqrt_eq_rpow]
  have hrpowL : (Real.log T) ^ (3 / 2 : ℝ) = Real.log T * √(Real.log T) := by
    rw [show (Real.log T) ^ (3 / 2 : ℝ) = (Real.log T) ^ (1 : ℝ) * (Real.log T) ^ (1 / 2 : ℝ) by
      rw [← Real.rpow_add hL6]; norm_num]
    rw [Real.rpow_one, Real.sqrt_eq_rpow]
  have hsup : (Real.log z) ^ (3 / 2 : ℝ) = (3 * √3) * (Real.log T * √(Real.log T)) := by
    rw [hlogz, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hL0, hrpow3, hrpowL]
  have hcoef : (1.4341 : ℝ) ≤ 0.276 * (3 * √3) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hP : (0:ℝ) ≤ T ^ 2 * √T := by positivity
  have hQ : (0:ℝ) ≤ Real.log T * √(Real.log T) := by positivity
  have hC : 1.4341 * ((T ^ 2 * √T) * (Real.log T * √(Real.log T)))
      ≤ (0.276 * (3 * √3)) * ((T ^ 2 * √T) * (Real.log T * √(Real.log T))) :=
    mul_le_mul_of_nonneg_right hcoef (by positivity)
  have hfin : 1.4341 * (T ^ 2 * √T) * (Real.log T * √(Real.log T)) + 3702 * Real.log T * T ^ 2
      ≤ 0.276 * z ^ (5 / 6 : ℝ) * (Real.log z) ^ (3 / 2 : ℝ) + 1234 * z ^ (2 / 3 : ℝ) * Real.log z := by
    rw [hZ56, hZ23, hsup, hlogz]
    nlinarith [hC]
  linarith [key, hfin]
