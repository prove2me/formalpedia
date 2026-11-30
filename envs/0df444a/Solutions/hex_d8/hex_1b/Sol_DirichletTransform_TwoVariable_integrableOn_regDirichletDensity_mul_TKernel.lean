-- Prove2me | solution 1 for DirichletTransform.TwoVariable.integrableOn_regDirichletDensity_mul_TKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:26:19.929973+00:00
-- url     : https://prove2.me/submissions/2b7f7df1-353c-4fb9-a7dc-1e8dd23075ca

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Definitions.hex_89.hex_c4.Def_Carlson_TwoVariable_T
public import Theorems.hex_b7.hex_72.Thm_DirichletTransform_integrableOn_regDirichletDensity_mul_carlsonTKernel


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution
    {b₀ b₁ x y : ℂ} (hb : pair b₀ b₁ ∈ mvBetaConvergent)
    (hxy : TVariableDomain x y) :
    IntegrableOn (fun u : Fin 2 → ℝ =>
      regDirichletDensity (pair b₀ b₁) u *
        carlsonTKernel (carlsonAffineForm (pair x y) u))
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) MeasureTheory.Measure.stdSimplexMeasure :=
  integrableOn_regDirichletDensity_mul_carlsonTKernel hb hxy
end DirichletTransform.TwoVariable
