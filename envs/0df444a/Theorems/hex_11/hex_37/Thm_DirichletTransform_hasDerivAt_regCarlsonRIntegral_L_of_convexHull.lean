-- Prove2me | Theorems.hex_11.hex_37.Thm_DirichletTransform_hasDerivAt_regCarlsonRIntegral_L_of_convexHull
-- name    : DirichletTransform.hasDerivAt_regCarlsonRIntegral_L_of_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:29:50.203239+00:00
-- url     : https://prove2.me/theorems/1137a1e3-1702-55f2-aaac-eae63bac47bb
-- title:
--   Dirichlet Transform: has Deriv At reg Carlson RIntegral L of convex Hull
-- statement:
--   Differentiating the native R-integral inserts the logarithm on the full
--   convex-hull-admissible node domain, with no right-half-plane restriction.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitIntegral.lean#L58-L65
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitIntegral.lean#L58-L65

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
public import Definitions.hex_67.hex_06.Def_Carlson_L_SlitIntegral
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_regCarlsonRIntegral_L_of_convexHull (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    HasDerivAt (fun s => regCarlsonRIntegral s b z) (regCarlsonLIntegral t b z) t := by sorry
