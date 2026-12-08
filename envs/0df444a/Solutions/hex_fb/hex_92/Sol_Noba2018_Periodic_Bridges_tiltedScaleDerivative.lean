-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.tiltedScaleDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:10:31.336771+00:00
-- url     : https://prove2.me/submissions/b10468d2-e18b-48bf-b866-354e12fad42b

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (r θ x : ℝ) (hx : 0 < x)
    (hW : ContinuousOn W (Ici 0))
    (hWm : Measurable W) :
    let Z := fun x : ℝ => if x < 0 then Real.exp (θ*x) else
      Real.exp (θ*x) - r*(∫ y in (0:ℝ)..x, Real.exp (θ*(x-y))*W y)
    HasDerivAt Z (θ*Z x-r*W x) x := by
  let f (y : ℝ) := Real.exp (-θ*y)*W y
  let A (y : ℝ) := ∫ z in (0:ℝ)..y, f z
  let E (y : ℝ) := Real.exp (θ*y)
  have hc : ContinuousOn f (Ici 0) := (by fun_prop : Continuous (fun y : ℝ => Real.exp (-θ*y))).continuousOn.mul hW
  have hc' : ContinuousAt f x := (hc x hx.le).continuousAt (Ici_mem_nhds hx)
  have hf : Measurable f := (by fun_prop : Measurable (fun y : ℝ => Real.exp (-θ*y))).mul hWm
  have hi : IntervalIntegrable f volume 0 x :=
    (hc.mono (show uIcc (0:ℝ) x ⊆ Ici 0 by rw [uIcc_of_le hx.le]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hDerA : HasDerivAt A (f x) x :=
    intervalIntegral.integral_hasDerivAt_right hi hf.stronglyMeasurable.stronglyMeasurableAtFilter hc'
  have hDerE : HasDerivAt E (θ*E x) x := by
    simpa [E, mul_comm] using ((hasDerivAt_id x).const_mul θ).exp
  have hE (u : ℝ) : Real.exp (θ*(u - x)) * W x = E u * f x := by
    rw [show θ*(u-x) = θ*u + -θ*x by ring,Real.exp_add]
    simp [E,f,mul_assoc]
  have hShape (u : ℝ) : (∫ y in (0:ℝ)..u, Real.exp (θ*(u-y))*W y) = E u * A u := by
    change (∫ y in (0:ℝ)..u, Real.exp (θ*(u-y))*W y) = E u * (∫ y in (0:ℝ)..u, f y)
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext y
    rw [show θ*(u-y) = θ*u + -θ*y by ring,Real.exp_add]
    simp [E,f,mul_assoc]
  dsimp only
  let G (u : ℝ) := if u < 0 then Real.exp (θ*u) else
    Real.exp (θ*u) - r*(∫ y in (0:ℝ)..u, Real.exp (θ*(u-y))*W y)
  have hEq : G =ᶠ[𝓝 x] fun u => E u*(1-r*A u) := by
    filter_upwards [Ioi_mem_nhds hx] with u hu
    have hu' : ¬ u < 0 := not_lt_of_ge (le_of_lt (show 0 < u from hu))
    simp only [G,if_neg hu',hShape]
    change E u-r*(E u*A u)=E u*(1-r*A u)
    ring
  have hG := (hDerE.mul ((hasDerivAt_const x (1:ℝ)).sub (hDerA.const_mul r))).congr_of_eventuallyEq hEq
  have hProd : E x*f x = W x := by
    change Real.exp (θ*x)*(Real.exp (-θ*x)*W x) = W x
    rw [← mul_assoc,← Real.exp_add,show θ*x + -θ*x = 0 by ring,Real.exp_zero,one_mul]
  have H := hEq.eq_of_nhds
  change HasDerivAt G (θ*G x - r*W x) x
  have HH : θ*E x*(1-r*A x)+E x*(0-r*f x) = θ*G x-r*W x := by
    rw [H,← hProd]
    ring
  rw [← HH]
  exact hG
