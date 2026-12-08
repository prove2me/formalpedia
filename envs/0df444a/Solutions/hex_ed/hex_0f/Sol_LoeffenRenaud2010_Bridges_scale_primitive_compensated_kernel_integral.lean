-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.scale_primitive_compensated_kernel_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:54:29.265762+00:00
-- url     : https://prove2.me/submissions/26881e97-4dd2-404c-813b-d61b3c027244

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
set_option autoImplicit false

theorem solution (W : ℝ → ℝ)
    (hW : ∀ a b, IntervalIntegrable W volume a b)
    (hNeg : ∀ x < 0, W x = 0)
    (x u k : ℝ) (hu : u ≤ 0) :
    let I := fun x => ∫ y in (0 : ℝ)..x, W y
    let J := fun x => ∫ y in (0 : ℝ)..x, I y
    (∫ t in (0 : ℝ)..x, I (t+u)-I t-k*W t) = J (x+u)-J x-k*I x := by
  let I := fun x => ∫ y in (0 : ℝ)..x, W y
  let J := fun x => ∫ y in (0 : ℝ)..x, I y
  have hWI : Continuous I := intervalIntegral.continuous_primitive hW 0
  have hI : ∀ a b, IntervalIntegrable I volume a b := fun a b => hWI.intervalIntegrable a b
  have hIneg (v : ℝ) (hv : v ≤ 0) : I v = 0 := by
    change (∫ y in (0 : ℝ)..v, W y) = 0
    rw [intervalIntegral.integral_of_ge hv,integral_Ioc_eq_integral_Ioo]
    have H : (∫ y in Ioo v (0 : ℝ), W y) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun y hy => hNeg y hy.2)
    rw [H,neg_zero]
  have hJu : J u = 0 := by
    change (∫ y in (0 : ℝ)..u, I y) = 0
    rw [intervalIntegral.integral_of_ge hu]
    have H : (∫ y in Ioc u (0 : ℝ), I y) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun y hy => hIneg y hy.2)
    rw [H,neg_zero]
  change (∫ t in (0 : ℝ)..x, I (t+u)-I t-k*W t) = J (x+u)-J x-k*I x
  have hshift : IntervalIntegrable (fun t => I (t+u)) volume 0 x :=
    (hWI.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub
    (f := fun t => I (t+u)-I t) (g := fun t => k*W t)
    (hshift.sub (hI 0 x)) ((hW 0 x).const_mul k),
    intervalIntegral.integral_sub (f := fun t => I (t+u)) (g := I) hshift (hI 0 x),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (f := I) (a := 0) (b := x) u,zero_add]
  have he : (∫ y in u..x+u, I y) = J (x+u) := by
    have H := intervalIntegral.integral_add_adjacent_intervals (hI 0 u) (hI u (x+u))
    change J u+(∫ y in u..x+u,I y)=J (x+u) at H
    simpa only [hJu,zero_add] using H
  rw [he]
