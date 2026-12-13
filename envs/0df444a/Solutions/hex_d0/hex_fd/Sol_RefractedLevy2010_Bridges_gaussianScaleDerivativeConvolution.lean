-- Prove2me | solution 1 for RefractedLevy2010.Bridges.gaussianScaleDerivativeConvolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:07:53.906626+00:00
-- url     : https://prove2.me/submissions/b8b05f48-3b0b-484b-a7aa-74e1b5783776

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_e5.hex_43.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_integrable
import Theorems.hex_54.hex_73.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_product
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_e8.hex_d9.Thm_RefractedLevy2010_Bridges_localSignedCausalConvolution

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution (W V : ℝ → ℝ) (δ g B : ℝ) (hB : 0≤B)
    (hV0 : ∀ z<0,V z=0) (hVc : ContinuousOn V (Ici 0)) (hVmon : Monotone V) (hVn : ∀ z,0≤V z)
    (hWc : ContinuousOn (deriv W) (Ioi 0)) (hDv : ContinuousOn (deriv V) (Ioi 0))
    (hJ : ∀ t≥0,IntegrableOn (deriv (deriv W)) (Ioc 0 t))
    (hT : ∀ θ>B,
      IntegrableOn (fun z=>Real.exp (-θ*z)*deriv W z) (Ioi 0) ∧
      IntegrableOn (fun z=>Real.exp (-θ*z)*deriv V z) (Ioi 0) ∧
      IntegrableOn (fun z=>Real.exp (-θ*z)*V z) (Ioi 0) ∧
      IntegrableOn (fun z=>Real.exp (-θ*z)*deriv (deriv W) z) (Ioi 0) ∧
      tailLaplace (deriv (deriv W)) θ 0 = θ*tailLaplace (deriv W) θ 0-g ∧
      tailLaplace (deriv V) θ 0-tailLaplace (deriv W) θ 0 =
        δ*tailLaplace V θ 0*(θ*tailLaplace (deriv W) θ 0)) :
    ∀ x>0, deriv V x = deriv W x+δ*(g*V x+∫ z in (0:ℝ)..x,V (x-z)*deriv (deriv W) z) := by
  let J := deriv (deriv W)
  let C (x : ℝ) := ∫ z in Ioi (0:ℝ),J z*V (x-z)
  let F (x : ℝ) := δ*(g*V x+C x)
  let G (x : ℝ) := deriv V x-deriv W x
  obtain ⟨_,hC⟩ := Bridges.localSignedCausalConvolution J V (measurable_deriv _) hJ
    hVc hV0 (hVmon.monotoneOn _) hVn
  have hFc : ContinuousOn F (Ioi 0) := continuousOn_const.mul
    ((continuousOn_const.mul (hVc.mono Ioi_subset_Ici_self)).add hC.continuousOn)
  have hGc : ContinuousOn G (Ioi 0) := hDv.sub hWc
  have hCut (x : ℝ) (hx : 0<x) : C x=∫ z in Ioc (0:ℝ) x,J z*V (x-z) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro s hs
    have hxs : x < s := lt_of_not_ge (fun H => hs.2 ⟨hs.1,H⟩)
    rw [hV0 _ (sub_neg.mpr hxs),mul_zero]
  have hEq : ∀ x>0,F x=G x := continuousOn_Ioi_eq_of_laplace_eq_signed F G B hFc hGc (by
    intro θ hθ
    obtain ⟨hW,hDV,hV,hJI,hJt,hAlg⟩ := hT θ hθ
    have hI := positive_causal_convolution_laplace_integrable J V θ
      (by simpa only [J,neg_mul] using hJI) (by simpa only [neg_mul] using hV)
    have hCi : IntegrableOn (fun x=>Real.exp (-θ*x)*C x) (Ioi 0) := by
      apply hI.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with x hx
      rw [hCut x hx,neg_mul]
    have hFForm (x : ℝ) : Real.exp (-θ*x)*F x =
        δ*(g*(Real.exp (-θ*x)*V x)+Real.exp (-θ*x)*C x) := by dsimp [F]; ring
    refine ⟨?_,?_,?_⟩
    · simp_rw [hFForm]
      exact ((hV.const_mul g).add hCi).const_mul δ
    · simp only [G,mul_sub]
      exact hDV.sub hW
    · simp_rw [hFForm,G,mul_sub]
      rw [integral_const_mul,integral_add (hV.const_mul g) hCi,integral_const_mul,integral_sub hDV hW]
      have H := positive_causal_convolution_laplace_product J V θ
        (by simpa only [J,neg_mul] using hJI) (by simpa only [neg_mul] using hV)
      have hcc : tailLaplace C θ 0 = tailLaplace J θ 0 * tailLaplace V θ 0 := by
        unfold tailLaplace
        rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x=>Real.exp (-(θ*x))*
          (∫ z in Ioc (0:ℝ) x,J z*V (x-z))) (fun x hx=>by rw [hCut x hx,neg_mul])]
        simpa only [neg_mul] using H
      change δ*(g*tailLaplace V θ 0+tailLaplace C θ 0) =
        tailLaplace (deriv V) θ 0-tailLaplace (deriv W) θ 0
      rw [hcc,show tailLaplace J θ 0=_ from hJt,hAlg]
      ring)
  intro x hx
  have h := hEq x hx
  dsimp only [F,G] at h
  rw [hCut x hx,← intervalIntegral.integral_of_le hx.le] at h
  simp_rw [J,mul_comm (deriv (deriv W) _)] at h
  linarith
