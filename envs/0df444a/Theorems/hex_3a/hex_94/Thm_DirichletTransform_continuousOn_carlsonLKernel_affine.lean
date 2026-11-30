-- Prove2me | Theorems.hex_3a.hex_94.Thm_DirichletTransform_continuousOn_carlsonLKernel_affine
-- name    : DirichletTransform.continuousOn_carlsonLKernel_affine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:51:03.230495+00:00
-- url     : https://prove2.me/theorems/3a94d7b2-9bf5-5194-abff-66c4536a861a
-- title:
--   Dirichlet Transform: continuous On carlson LKernel affine
-- statement:
--   The log-power integrand is continuous on the compact simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Deriv.lean#L52-L58
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Deriv.lean#L52-L58

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.continuousOn_carlsonLKernel_affine (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    ContinuousOn (fun u => carlsonLKernel t (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι) := by sorry
