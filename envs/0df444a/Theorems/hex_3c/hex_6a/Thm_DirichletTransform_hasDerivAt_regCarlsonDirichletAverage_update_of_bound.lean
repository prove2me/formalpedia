-- Prove2me | Theorems.hex_3c.hex_6a.Thm_DirichletTransform_hasDerivAt_regCarlsonDirichletAverage_update_of_bound
-- name    : DirichletTransform.hasDerivAt_regCarlsonDirichletAverage_update_of_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:13.663925+00:00
-- url     : https://prove2.me/theorems/3c6aab7f-412d-546a-bc77-84837cf37698
-- title:
--   Dirichlet Transform: has Deriv At reg Carlson Dirichlet Average update of bound
-- statement:
--   Differentiation under a regularized Carlson average under a local uniform bound for the
--   derivative on the affine combinations met by the simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Deriv.lean#L20-L118
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Deriv.lean#L20-L118

module
public import Definitions.hex_f9.hex_5e.Def_Dirichlet_Average_Associated_Relations
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_regCarlsonDirichletAverage_update_of_bound
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (i : ι)
    {f f' : ℂ → ℂ} {s : Set ℂ} (hs : s ∈ nhds (z i))
    (hf : ∀ w ∈ s, ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      HasDerivAt f (f' (carlsonAffineForm (Function.update z i w) u))
        (carlsonAffineForm (Function.update z i w) u))
    (hf'_continuous : ∀ w ∈ s, ContinuousOn f'
      (carlsonAffineForm (Function.update z i w) '' Convexity.StdSimplex.coordinateSet ℝ ι)) {C : ℝ}
    (hf'_bound : ∀ w ∈ s, ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      ‖f' (carlsonAffineForm (Function.update z i w) u)‖ ≤ C) :
    HasDerivAt
      (fun w ↦ regCarlsonDirichletAverage b (Function.update z i w) f)
      (regDirichletIntegral b
        (fun u ↦ (u i : ℂ) * f' (carlsonAffineForm z u)))
      (z i) := by sorry
