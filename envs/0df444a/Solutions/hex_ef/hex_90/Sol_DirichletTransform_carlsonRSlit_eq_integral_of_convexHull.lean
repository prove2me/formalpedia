-- Prove2me | solution 1 for DirichletTransform.carlsonRSlit_eq_integral_of_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:11:54.038206+00:00
-- url     : https://prove2.me/submissions/487d7f04-c908-4d4e-8b75-ee7a7aacc955

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
public import Theorems.hex_4c.hex_38.Thm_DirichletTransform_regCarlsonRSlit_eq_integral_of_convexHull

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    carlsonRSlit t b z = carlsonRIntegral t b z := by
  rw [carlsonRSlit, carlsonRIntegral, regCarlsonRSlit_eq_integral_of_convexHull t hb hz]
end DirichletTransform
