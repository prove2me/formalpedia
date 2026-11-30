-- Prove2me | solution 1 for DirichletTransform.regCarlsonLSlit_tangent_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:51:12.427131+00:00
-- url     : https://prove2.me/submissions/cf91156f-e957-4d24-b015-30ccc7a9c408

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Theorems.hex_34.hex_06.Thm_DirichletTransform_analyticOnNhd_regCarlsonLSlit
public import Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
public import Theorems.hex_30.hex_9f.Thm_DirichletTransform_regCarlsonLContinued_tangent_sub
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
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j : ι) :
    (z i - z j) * (t * regCarlsonLSlit (t - 1) b z + regCarlsonRSlit (t - 1) b z) =
      regCarlsonLSlit t (b - Pi.single j 1) z - regCarlsonLSlit t (b - Pi.single i 1) z := by
  have hleft : AnalyticOnNhd ℂ (fun w : ι → ℂ =>
      (w i - w j) * (t * regCarlsonLSlit (t - 1) b w + regCarlsonRSlit (t - 1) b w))
      carlsonRSlitDomain := by
    intro w hw
    exact (((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt w).sub
      ((ContinuousLinearMap.proj j : (ι → ℂ) →L[ℂ] ℂ).analyticAt w)).mul
        ((analyticAt_const.mul (analyticOnNhd_regCarlsonLSlit (t - 1) b w hw)).add
          (analyticOnNhd_regCarlsonRSlit (t - 1) b w hw))
  apply eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane hleft
    ((analyticOnNhd_regCarlsonLSlit t _).sub (analyticOnNhd_regCarlsonLSlit t _)) ?_ hz
  intro w hw
  change (w i - w j) * (t * regCarlsonLSlit (t - 1) b w + regCarlsonRSlit (t - 1) b w) =
    regCarlsonLSlit t (b - Pi.single j 1) w - regCarlsonLSlit t (b - Pi.single i 1) w
  simp_rw [regCarlsonLSlit_eq_continued _ _ hw, regCarlsonRSlit_eq_continued _ _ hw]
  exact regCarlsonLContinued_tangent_sub t b hw i j
end DirichletTransform
