-- Prove2me | solution 1 for DirichletTransform.regCarlsonLSlit_eq_addDirichletUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:17:55.824438+00:00
-- url     : https://prove2.me/submissions/603c99fd-3925-41ef-ac13-9c9da74dba5b

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Theorems.hex_34.hex_06.Thm_DirichletTransform_analyticOnNhd_regCarlsonLSlit
public import Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
public import Theorems.hex_a0.hex_df.Thm_DirichletTransform_regCarlsonLContinued_eq_addDirichletUnit
public import Theorems.hex_ac.hex_00.Thm_DirichletTransform_regCarlsonLSlit_eq_continued
public import Theorems.hex_42.hex_4b.Thm_DirichletTransform_regCarlsonRSlit_eq_continued


set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i : ι) :
    regCarlsonLSlit t b z =
      ((∑ j, b j) + t) * regCarlsonLSlit t (addDirichletUnit b i) z -
        t * z i * regCarlsonLSlit (t - 1) (addDirichletUnit b i) z +
        regCarlsonRSlit t (addDirichletUnit b i) z -
        z i * regCarlsonRSlit (t - 1) (addDirichletUnit b i) z := by
  apply eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane (analyticOnNhd_regCarlsonLSlit t b) ?_ ?_ hz
  · intro w hw
    have hcoord := (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt w
    exact (((analyticAt_const.mul (analyticOnNhd_regCarlsonLSlit t _ w hw)).sub
      ((analyticAt_const.mul hcoord).mul (analyticOnNhd_regCarlsonLSlit (t - 1) _ w hw))).add
      (analyticOnNhd_regCarlsonRSlit t _ w hw)).sub
        (hcoord.mul (analyticOnNhd_regCarlsonRSlit (t - 1) _ w hw))
  · intro w hw
    change regCarlsonLSlit t b w =
      ((∑ j, b j) + t) * regCarlsonLSlit t (addDirichletUnit b i) w -
        t * w i * regCarlsonLSlit (t - 1) (addDirichletUnit b i) w +
        regCarlsonRSlit t (addDirichletUnit b i) w -
        w i * regCarlsonRSlit (t - 1) (addDirichletUnit b i) w
    simp_rw [regCarlsonLSlit_eq_continued _ _ hw, regCarlsonRSlit_eq_continued _ _ hw]
    exact regCarlsonLContinued_eq_addDirichletUnit t b hw i
end DirichletTransform
