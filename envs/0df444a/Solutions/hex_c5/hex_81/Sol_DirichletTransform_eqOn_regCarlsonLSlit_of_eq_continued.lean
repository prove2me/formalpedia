-- Prove2me | solution 1 for DirichletTransform.eqOn_regCarlsonLSlit_of_eq_continued
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:45:51.636966+00:00
-- url     : https://prove2.me/submissions/85183092-02d4-4dc7-b666-8b5c415f9872

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Theorems.hex_34.hex_06.Thm_DirichletTransform_analyticOnNhd_regCarlsonLSlit
public import Theorems.hex_ac.hex_00.Thm_DirichletTransform_regCarlsonLSlit_eq_continued
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane


set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {t : ℂ} {b : ι → ℂ} {F : (ι → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F carlsonRSlitDomain)
    (heq : ∀ z (hz : z ∈ carlsonRVariableDomain), F z = regCarlsonLContinued t z hz b) :
    EqOn F (regCarlsonLSlit t b) carlsonRSlitDomain :=
  eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane hF (analyticOnNhd_regCarlsonLSlit t b)
    (fun z hz => (heq z hz).trans (regCarlsonLSlit_eq_continued t b hz).symm)
end DirichletTransform
