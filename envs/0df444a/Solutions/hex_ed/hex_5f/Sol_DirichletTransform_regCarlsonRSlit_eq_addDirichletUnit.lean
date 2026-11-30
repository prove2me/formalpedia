-- Prove2me | solution 1 for DirichletTransform.regCarlsonRSlit_eq_addDirichletUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:49:32.341242+00:00
-- url     : https://prove2.me/submissions/4480788c-6ea7-4a3a-97ba-6a87064d2741

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
public import Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
public import Theorems.hex_b7.hex_98.Thm_DirichletTransform_regCarlsonRContinued_eq_addDirichletUnit
public import Theorems.hex_42.hex_4b.Thm_DirichletTransform_regCarlsonRSlit_eq_continued


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i : ι) :
    regCarlsonRSlit t b z =
      ((∑ j, b j) + t) * regCarlsonRSlit t (addDirichletUnit b i) z -
        t * z i * regCarlsonRSlit (t - 1) (addDirichletUnit b i) z := by
  have hright : AnalyticOnNhd ℂ (fun w =>
      ((∑ j, b j) + t) * regCarlsonRSlit t (addDirichletUnit b i) w -
        t * w i * regCarlsonRSlit (t - 1) (addDirichletUnit b i) w) carlsonRSlitDomain := by
    intro w hw
    exact (analyticAt_const.mul (analyticOnNhd_regCarlsonRSlit t _ w hw)).sub
      ((analyticAt_const.mul ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt w)).mul
        (analyticOnNhd_regCarlsonRSlit (t - 1) _ w hw))
  apply eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
    (analyticOnNhd_regCarlsonRSlit t b) hright ?_ hz
  intro w hw
  simp_rw [regCarlsonRSlit_eq_continued _ _ hw]
  exact regCarlsonRContinued_eq_addDirichletUnit t b hw i
end DirichletTransform
