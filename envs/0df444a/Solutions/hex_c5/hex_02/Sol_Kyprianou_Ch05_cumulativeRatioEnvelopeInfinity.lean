-- Prove2me | solution 1 for Kyprianou.Ch05.cumulativeRatioEnvelopeInfinity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:07:13.371188+00:00
-- url     : https://prove2.me/submissions/c8a4f3a1-103b-4405-93c7-333145f7572c

import Mathlib
import Theorems.hex_3b.hex_9d.Thm_Kyprianou_Ch05_dyadicIncreasingPowerBound
open MeasureTheory Filter Set
open Kyprianou.Ch05
set_option autoImplicit false

/-- A doubling estimate gives a uniform exponential-polynomial majorant. -/
theorem solution
    (F : Real → Real) (rho p : Real) (hrho : 0 ≤ rho) (hp : rho < p)
    (hm : Monotone F) (hn : ∀ x : Real, 0 ≤ F x)
    (hpos : ∀ᶠ x in atTop, 0 < F x)
    (hDouble : Tendsto (fun x => F (2*x)/F x) atTop (nhds ((2:Real)^rho))) :
    ∀ᶠ x : Real in atTop, ∀ y : Real, 0 < y →
      ‖Real.exp (-y)*(F (x*y)/F x)‖ ≤ Real.exp (-y)*(1+(2*y)^p) := by
  have hlt : (2:Real)^rho < (2:Real)^p :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp
  have hd : ∀ᶠ x : Real in atTop, F (2*x) ≤ (2:Real)^p * F x := by
    filter_upwards [hpos,hDouble.eventually (Iio_mem_nhds hlt)] with x hx hh
    exact (div_lt_iff₀ hx).mp hh |>.le
  obtain ⟨a,ha⟩ := eventually_atTop.1 hd
  let A := max a 1
  have hA : 0 < A := lt_of_lt_of_le (by norm_num : (0:Real)<1) (le_max_right _ _)
  filter_upwards [eventually_ge_atTop A,hpos] with x hx hfx
  intro y hy
  have hx0 := hA.trans_le hx
  have hrat : 0 ≤ F (x*y)/F x := div_nonneg (hn _) hfx.le
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hrat)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  by_cases h : 1 ≤ y
  · have hh := dyadicIncreasingPowerBound F A p x y hA
      (hrho.trans hp.le) hx h (fun z _ => hn z) (hm.monotoneOn (Ici A))
      (fun z hz => ha z ((le_max_left a 1).trans hz))
    rw [mul_comm x y]
    exact ((div_le_iff₀ hfx).2 hh).trans (by linarith)
  · have hh : F (x*y) ≤ F x := hm (by nlinarith [le_of_not_ge h])
    have hr : F (x*y)/F x ≤ 1 := (div_le_iff₀ hfx).2 (by simpa using hh)
    exact hr.trans
      (by linarith [Real.rpow_nonneg (by positivity : (0:Real) ≤ 2*y) p])
