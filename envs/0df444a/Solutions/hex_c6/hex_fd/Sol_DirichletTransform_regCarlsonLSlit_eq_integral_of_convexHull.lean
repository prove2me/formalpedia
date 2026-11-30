-- Prove2me | solution 1 for DirichletTransform.regCarlsonLSlit_eq_integral_of_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:36:22.878162+00:00
-- url     : https://prove2.me/submissions/31f6430b-655f-46d7-a23f-e8af5df6c3bc

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
public import Definitions.hex_67.hex_06.Def_Carlson_L_SlitIntegral
public import Theorems.hex_9e.hex_8e.Thm_DirichletTransform_isRegCarlsonContinuation_regCarlsonLSlit_of_convexHull
public import Theorems.hex_97.hex_ba.Thm_DirichletTransform_IsRegCarlsonContinuation_eq_native


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    regCarlsonLSlit t b z = regCarlsonLIntegral t b z :=
  (isRegCarlsonContinuation_regCarlsonLSlit_of_convexHull t hz).eq_native hb
end DirichletTransform
