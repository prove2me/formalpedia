-- Prove2me | solution 1 for Noba2018.Periodic.laplaceMixtureAnalytic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:02:11.924052+00:00
-- url     : https://prove2.me/submissions/edf408be-781f-47f7-9082-cdae49bf808b

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The exponentially weighted finite mixture is analytic in the positive half-line,
so the source's stronger analytic-order Lean smoothness statement follows. -/
theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (A α : ℝ) (W : ℝ → ℝ)
    (hW : ∀ x > 0, W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ) :
    ContDiffOn ℝ ⊤ W (Ioi 0) := by
  let ν := μ.restrict (Ioi (0 : ℝ))
  let C (z : ℂ) := ∫ t, Complex.exp (-z*(t:ℂ)) ∂ν
  let D : Set ℂ := {z | 0 < z.re}
  have hD : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have haes : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hF (z : ℂ) : AEStronglyMeasurable (fun t : ℝ => Complex.exp (-z*(t:ℂ))) ν :=
    (by fun_prop : Continuous (fun t : ℝ => Complex.exp (-z*(t:ℂ)))).aestronglyMeasurable
  have hnorm (z : ℂ) (t : ℝ) : ‖Complex.exp (-z*(t:ℂ))‖ = Real.exp (-z.re*t) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hI (z : ℂ) (hz : z ∈ D) : Integrable (fun t : ℝ => Complex.exp (-z*(t:ℂ))) ν := by
    have hz' : 0 < z.re := hz
    apply (integrable_const (1:ℝ) (μ := ν)).mono' (hF z)
    filter_upwards [haes] with t ht
    rw [hnorm]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz'.le) ht.le)
  have hCA : AnalyticOnNhd ℂ C D := by
    apply (Complex.analyticOnNhd_iff_differentiableOn hD).mpr
    intro z hz
    have hz' : 0 < z.re := hz
    let a := z.re/2
    have ha : 0 < a := half_pos hz'
    have he : {w : ℂ | a < w.re} ∈ 𝓝 z :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz')
    have hF' (w : ℂ) : AEStronglyMeasurable (fun t : ℝ => -(t:ℂ)*Complex.exp (-w*(t:ℂ))) ν :=
      (by fun_prop : Continuous (fun t : ℝ => -(t:ℂ)*Complex.exp (-w*(t:ℂ)))).aestronglyMeasurable
    have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
      (F := fun w t => Complex.exp (-w*(t:ℂ)))
      (F' := fun w t => -(t:ℂ)*Complex.exp (-w*(t:ℂ)))
      (bound := fun _ => 1/a) he (.of_forall hF) (hI z hz) (hF' z) ?_ (integrable_const _) ?_
    · exact H.2.differentiableAt.differentiableWithinAt
    · filter_upwards [haes] with t ht w hw
      have hw' : a < w.re := hw
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le, hnorm]
      have hh := Real.add_one_le_exp (a*t)
      have hh' : a*t ≤ Real.exp (a*t) := by linarith
      calc
        t*Real.exp (-w.re*t) ≤ t*Real.exp (-a*t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg hw'.le) ht.le)) ht.le
        _ ≤ 1/a := by
          apply (le_div_iff₀ ha).2
          rw [show t*Real.exp (-a*t)*a = a*t*Real.exp (-(a*t)) by ring]
          have hmul := mul_le_mul_of_nonneg_right hh' (Real.exp_pos (-(a*t))).le
          simpa only [← Real.exp_add,add_neg_cancel,Real.exp_zero] using hmul
    · exact .of_forall fun t w _ => by
        simpa [id_eq,mul_comm] using (((hasDerivAt_id w).const_mul (-(t:ℂ))).cexp)
  let G (z : ℂ) := (A:ℂ)*Complex.exp ((α:ℂ)*z)-C z
  have hG (x : ℝ) (hx : 0 < x) : AnalyticAt ℂ G (x:ℂ) := by
    have hc : AnalyticAt ℂ C (x:ℂ) := hCA _ (by simpa [D] using hx)
    have he : AnalyticAt ℂ (fun z : ℂ => (A:ℂ)*Complex.exp ((α:ℂ)*z)) (x:ℂ) := by fun_prop
    exact he.sub hc
  have hR (x : ℝ) (hx : 0 < x) : AnalyticAt ℝ (fun y : ℝ => (G (y:ℂ)).re) x := by
    have hA : AnalyticAt ℝ G (x:ℂ) := (hG x hx).restrictScalars
    have hcomp : AnalyticAt ℝ (fun y : ℝ => G (y:ℂ)) x :=
      hA.comp (Complex.ofRealCLM.analyticAt x)
    exact AnalyticAt.comp (f := fun y : ℝ => G (y:ℂ)) (x := x) (Complex.reCLM.analyticAt (G (x:ℂ))) hcomp
  refine fun x hx => ((hR x hx).congr ?_).contDiffAt.contDiffWithinAt
  filter_upwards [Ioi_mem_nhds hx] with y hy
  have he (t : ℝ) : Complex.exp (-(y:ℂ)*(t:ℂ)) = (Real.exp (-y*t) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]
  rw [hW y hy]
  change ((A:ℂ)*Complex.exp ((α:ℂ)*(y:ℂ)) - ∫ t, Complex.exp (-(y:ℂ)*(t:ℂ)) ∂ν).re =
    A*Real.exp (α*y) - ∫ t, Real.exp (-y*t) ∂ν
  have hf : Complex.exp ((α:ℂ)*(y:ℂ)) = (Real.exp (α*y) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_exp]
  rw [hf, ← Complex.ofReal_mul]
  simp only [he, integral_complex_ofReal, Complex.sub_re, Complex.ofReal_re]

