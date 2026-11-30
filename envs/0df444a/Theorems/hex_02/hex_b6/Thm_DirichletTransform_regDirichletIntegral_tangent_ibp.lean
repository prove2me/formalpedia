-- Prove2me | Theorems.hex_02.hex_b6.Thm_DirichletTransform_regDirichletIntegral_tangent_ibp
-- name    : DirichletTransform.regDirichletIntegral_tangent_ibp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:22.853079+00:00
-- url     : https://prove2.me/theorems/02b6a77a-c51b-469d-8fd8-c211c2a56cdd
-- title:
--   Dirichlet Transform: reg Dirichlet Integral tangent ibp
-- statement:
--   Tangential integration by parts, initially with exponents that vanish differentiably
--   at every boundary face. The Gamma normalization removes the usual exponent coefficients.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L149-L186
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L149-L186

module
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Topology Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regDirichletIntegral_tangent_ibp (i : ι) (j : {j : ι // j ≠ i})
    (b : ι → ℂ) (hb : ∀ k, 2 < (b k).re) {f : (ι → ℝ) → ℂ}
    (hf : ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι, DifferentiableAt ℝ f u)
    (hdf : ContinuousOn (fun u => fderiv ℝ f u (Pi.single (j : ι) 1 - Pi.single i 1))
      (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    regDirichletIntegral b (fun u => fderiv ℝ f u (Pi.single (j : ι) 1 - Pi.single i 1)) =
      regDirichletIntegral (b - Pi.single i 1) f -
        regDirichletIntegral (b - Pi.single (j : ι) 1) f := by sorry
