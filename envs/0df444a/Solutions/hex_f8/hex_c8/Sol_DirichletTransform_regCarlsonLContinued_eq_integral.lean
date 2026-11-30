-- Prove2me | solution 1 for DirichletTransform.regCarlsonLContinued_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:29:32.477607+00:00
-- url     : https://prove2.me/submissions/f00f8281-7f6b-45fb-9274-a27439a94151

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Theorems.hex_2e.hex_df.Thm_DirichletTransform_hasDerivAt_regCarlsonRIntegral_L
public import Theorems.hex_0a.hex_6b.Thm_DirichletTransform_regCarlsonRContinued_eq_integral


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) (hb : b ∈ mvBetaConvergent) :
    regCarlsonLContinued t z hz b = regCarlsonLIntegral t b z := by
  unfold regCarlsonLContinued
  simp_rw [regCarlsonRContinued_eq_integral _ hz hb]
  exact (hasDerivAt_regCarlsonRIntegral_L t hb hz).deriv
end DirichletTransform
