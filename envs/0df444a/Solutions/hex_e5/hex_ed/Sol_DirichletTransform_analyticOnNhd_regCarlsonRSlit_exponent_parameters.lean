-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonRSlit_exponent_parameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:10:29.455515+00:00
-- url     : https://prove2.me/submissions/7ea399bd-42a4-4633-8ace-8166c1b255b8

module
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Definitions.hex_b3.hex_04.Def_Carlson_R_SingleIntegralAnalytic
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Theorems.hex_40.hex_fe.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit_comp

set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution {z : ι → ℂ}
    (hz : z ∈ carlsonRSlitDomain) :
    AnalyticOnNhd ℂ (fun p : Option ι → ℂ =>
      regCarlsonRSlit (p none) (fun i => p (some i)) z) univ := by
  apply analyticOnNhd_regCarlsonRSlit_comp isOpen_univ
  · exact fun p _ => (ContinuousLinearMap.proj none : (Option ι → ℂ) →L[ℂ] ℂ).analyticAt p
  · intro p _
    exact analyticAt_pi_iff.mpr fun i =>
      (ContinuousLinearMap.proj (some i) : (Option ι → ℂ) →L[ℂ] ℂ).analyticAt p
  · exact analyticOnNhd_const
  · exact fun _ _ => hz
end DirichletTransform
