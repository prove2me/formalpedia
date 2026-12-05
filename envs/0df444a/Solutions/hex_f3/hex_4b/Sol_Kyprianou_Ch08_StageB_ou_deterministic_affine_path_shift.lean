-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.ou_deterministic_affine_path_shift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:30:07.90248+00:00
-- url     : https://prove2.me/submissions/ff6c96fa-d6dc-4812-affe-9c70c8919775

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (y r s t : ℝ) (hst : s ≤ t)
    (hF0 : IntervalIntegrable (fun u => r*Real.exp (r*u)*f u) volume 0 s)
    (hFt : IntervalIntegrable (fun u => r*Real.exp (r*u)*f u) volume s t) :
    Real.exp (-r*t) *
      (y + (Real.exp (r*t)*f t - ∫ u in (0:ℝ)..t, r*Real.exp (r*u)*f u)) =
    Real.exp (-r*(t-s)) * (Real.exp (-r*s) *
      (y + (Real.exp (r*s)*f s - ∫ u in (0:ℝ)..s, r*Real.exp (r*u)*f u))) +
    Real.exp (-r*(t-s)) *
      (Real.exp (r*(t-s))*(f t-f s) -
        ∫ u in (0:ℝ)..(t-s), r*Real.exp (r*u)*(f (s+u)-f s)) := by
  let K := fun u : ℝ => r*Real.exp (r*u)
  have hK : IntervalIntegrable K volume s t :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable s t
  have hPrim : (∫ u in s..t, K u) = Real.exp (r*t)-Real.exp (r*s) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => Real.exp (r*u))
      (fun u _ => ?_) hK
    have hd := ((hasDerivAt_id u).const_mul r).exp
    simpa only [K, id_eq, mul_one, mul_comm] using hd
  have hTail0 := intervalIntegral.integral_comp_add_left
    (f := fun u => K u*(f u-f s)) (a := (0:ℝ)) (b := t-s) s
  rw [add_zero, show s+(t-s)=t by ring] at hTail0
  have hTail :
      Real.exp (r*s) * (∫ u in (0:ℝ)..(t-s), K u*(f (s+u)-f s)) =
        (∫ u in s..t, K u*f u) - f s*(Real.exp (r*t)-Real.exp (r*s)) := by
    rw [← intervalIntegral.integral_const_mul]
    have heq (u : ℝ) : Real.exp (r*s)*(K u*(f (s+u)-f s)) =
      K (s+u)*(f (s+u)-f s) := by
      dsimp only [K]
      rw [mul_add, Real.exp_add]
      ring
    simp_rw [heq]
    rw [hTail0]
    have hSub (u : ℝ) : K u*(f u-f s) = K u*f u - f s*K u := by ring
    simp_rw [hSub]
    rw [intervalIntegral.integral_sub hFt (hK.const_mul _),
      intervalIntegral.integral_const_mul, hPrim]
  have hTot := (intervalIntegral.integral_add_adjacent_intervals hF0 hFt).symm
  rw [hTot]
  have h1 : Real.exp (-r*(t-s))*Real.exp (-r*s) = Real.exp (-r*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-r*(t-s)) = Real.exp (-r*t)*Real.exp (r*s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 (x : ℝ) : Real.exp (-r*x)*Real.exp (r*x) = 1 := by
    rw [← Real.exp_add, show -r*x+r*x = 0 by ring, Real.exp_zero]
  let A := y + (Real.exp (r*s)*f s - ∫ u in (0:ℝ)..s, K u*f u)
  let B := ∫ u in (0:ℝ)..(t-s), K u*(f (s+u)-f s)
  change _ = Real.exp (-r*(t-s))*(Real.exp (-r*s)*A) +
    Real.exp (-r*(t-s))*(Real.exp (r*(t-s))*(f t-f s)-B)
  rw [← mul_assoc (Real.exp (-r*(t-s))) (Real.exp (-r*s)) A, h1,
    mul_sub, ← mul_assoc (Real.exp (-r*(t-s))) (Real.exp (r*(t-s))) (f t-f s),
    h3, one_mul]
  have hB : Real.exp (-r*(t-s))*B = Real.exp (-r*t) *
    ((∫ u in s..t, K u*f u) - f s*(Real.exp (r*t)-Real.exp (r*s))) := by
    rw [h2, mul_assoc]
    exact congrArg (Real.exp (-r*t) * ·) hTail
  rw [hB]
  dsimp only [A]
  change Real.exp (-r*t) *
    (y + (Real.exp (r*t)*f t -
      ((∫ u in (0:ℝ)..s, K u*f u)+(∫ u in s..t, K u*f u)))) = _
  linear_combination (f t-f s) * (h3 t)
