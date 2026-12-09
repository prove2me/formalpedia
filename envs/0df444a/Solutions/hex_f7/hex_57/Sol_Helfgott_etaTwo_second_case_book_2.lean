-- Prove2me | solution 2 for Helfgott.etaTwo_second_case_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T08:09:56.387648+00:00
-- url     : https://prove2.me/submissions/8e2124af-e0a5-42f6-a755-7bc39855b1ee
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

open Helfgott in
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
  have hz0 : (0 : ℝ) < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  set T := z ^ (1/3:ℝ) with hTdef
  have hT0 : (0 : ℝ) < T := Real.rpow_pos_of_pos hz0 _
  have eT3 : T ^ (3:ℕ) = z := by
    rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le]
    norm_num
  have eT2 : T ^ (2:ℕ) = z ^ (2/3:ℝ) := by
    rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le]
    norm_num
  have esT : Real.sqrt T = z ^ (1/6:ℝ) := by
    rw [hTdef, Real.sqrt_eq_rpow, ← Real.rpow_mul hz0.le]
    norm_num
  have elT : Real.log T = (1/3) * Real.log z := by
    rw [hTdef, Real.log_rpow hz0]
  have hsT : Real.sqrt (Real.log T) = Real.sqrt (Real.log z) / Real.sqrt 3 := by
    rw [elT, show (1/3:ℝ) * Real.log z = Real.log z / 3 by ring,
      Real.sqrt_div' (Real.log z) (by norm_num : (0:ℝ) ≤ 3)]
  have hs3 : (1.73205:ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hT6 : (6e6:ℝ) ≤ T := by
    have hcube : (6e6:ℝ) ^ (3:ℕ) ≤ z := by
      norm_num
      linarith
    have hle : (6e6:ℝ) ^ (3:ℕ) ≤ T ^ (3:ℕ) := by
      rw [eT3]
      exact hcube
    exact (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 6e6) hT0.le
      (by norm_num : (3:ℕ) ≠ 0)).1 hle
  have happrox' : α + α = (((a : ℝ) / (q : ℝ) + δ / (T ^ (3:ℕ)) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [eT3]
    exact happrox
  have hqQ' : (q : ℝ) ≤ 3 / 4 * T ^ (2:ℕ) := by
    rw [eT2]
    exact hqQ
  have hδ' : |δ / (T ^ (3:ℕ))| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ (2:ℕ))) := by
    rw [eT3, eT2]
    exact hδ
  have hqT' : T / 6 < (q : ℝ) := by
    rw [hTdef]
    exact hqT
  have hcore := etaTwo_second_case_core_book T δ a q α hT6 happrox' hq1 hcop hqQ' hδ' hqT'
  rw [eT3] at hcore
  refine hcore.trans ?_
  have hL : Real.log z ^ (3/2:ℝ) = Real.log z * Real.sqrt (Real.log z) := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hlogz, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hA : T ^ (2:ℕ) * Real.sqrt T = z ^ (5/6:ℝ) := by
    rw [eT2, esT, ← Real.rpow_add hz0 (2/3:ℝ) (1/6:ℝ)]
    norm_num
  have hconst : 1.4341 * (1/3) * (1 / Real.sqrt 3) ≤ 0.276 := by
    have he : 1.4341 * (1/3) * (1 / Real.sqrt 3) = 1.4341 * (1/3) / Real.sqrt 3 := by ring
    rw [he, div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    have hm := mul_le_mul_of_nonneg_right hs3 (by norm_num : (0:ℝ) ≤ 0.276)
    have h1 : (1.4341:ℝ) * (1/3) ≤ (0.276:ℝ) * 1.73205 := by
      norm_num
    linarith [hm, h1]
  have hR0 : (0:ℝ) ≤ z ^ (5/6:ℝ) * (Real.log z * Real.sqrt (Real.log z)) := by positivity
  have e1 : 1.4341 * (T ^ (2:ℕ) * Real.sqrt T) * (Real.log T * Real.sqrt (Real.log T)) =
      (1.4341 * (1/3) * (1 / Real.sqrt 3)) * (z ^ (5/6:ℝ) * (Real.log z * Real.sqrt (Real.log z))) := by
    rw [hA, hsT, elT]
    field_simp
  have htarget : 0.276 * z ^ (5/6:ℝ) * Real.log z ^ (3/2:ℝ) =
      0.276 * (z ^ (5/6:ℝ) * (Real.log z * Real.sqrt (Real.log z))) := by
    rw [hL]
    ring
  have hterm1 : 1.4341 * (T ^ (2:ℕ) * Real.sqrt T) * (Real.log T * Real.sqrt (Real.log T)) ≤
      0.276 * z ^ (5/6:ℝ) * Real.log z ^ (3/2:ℝ) := by
    rw [e1, htarget]
    exact mul_le_mul_of_nonneg_right hconst hR0
  have hterm2 : 3702 * Real.log T * T ^ (2:ℕ) = 1234 * z ^ (2/3:ℝ) * Real.log z := by
    rw [elT, eT2]
    ring
  linarith [hterm1, hterm2]
