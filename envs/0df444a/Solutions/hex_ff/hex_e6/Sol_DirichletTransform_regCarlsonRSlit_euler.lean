-- Prove2me | solution 1 for DirichletTransform.regCarlsonRSlit_euler
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:50:12.502136+00:00
-- url     : https://prove2.me/submissions/03a83907-38ef-438f-801e-31c985cd6f40

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
public import Theorems.hex_a7.hex_7a.Thm_DirichletTransform_regCarlsonRContinued_euler
public import Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit
public import Theorems.hex_40.hex_fe.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit_comp
public import Theorems.hex_71.hex_d1.Thm_DirichletTransform_carlsonRSlitDomain_inv
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
public import Theorems.hex_91.hex_ac.Thm_DirichletTransform_isOpen_carlsonRSlitDomain
public import Theorems.hex_42.hex_4b.Thm_DirichletTransform_regCarlsonRSlit_eq_continued


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    regCarlsonRSlit t b z =
      (∏ i, z i ^ (-b i)) * regCarlsonRSlit (-(∑ i, b i) - t) b (fun i => (z i)⁻¹) := by
  have hinv : AnalyticOnNhd ℂ (fun w : ι → ℂ => fun i => (w i)⁻¹) carlsonRSlitDomain := by
    intro w hw
    apply analyticAt_pi_iff.mpr
    intro i
    exact ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt w).inv
      (slitPlane_ne_zero (hw i))
  have hR := analyticOnNhd_regCarlsonRSlit_comp isOpen_carlsonRSlitDomain
    (t := fun _ => -(∑ i, b i) - t) (b := fun _ => b)
    analyticOnNhd_const analyticOnNhd_const hinv (fun _ hw => carlsonRSlitDomain_inv hw)
  have hprod : AnalyticOnNhd ℂ (fun w : ι → ℂ => ∏ i, w i ^ (-b i)) carlsonRSlitDomain := by
    intro w hw
    apply Finset.analyticAt_fun_prod
    intro i _
    exact ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt w).cpow analyticAt_const (hw i)
  apply eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
    (analyticOnNhd_regCarlsonRSlit t b) (hprod.mul hR) ?_ hz
  intro w hw
  change regCarlsonRSlit t b w =
    (∏ i, w i ^ (-b i)) * regCarlsonRSlit (-(∑ i, b i) - t) b (fun i => (w i)⁻¹)
  rw [regCarlsonRSlit_eq_continued t b hw,
    regCarlsonRSlit_eq_continued _ b (carlsonRVariableDomain_inv hw)]
  exact regCarlsonRContinued_euler t b hw
end DirichletTransform
