-- Prove2me | solution 1 for DirichletTransform.carlsonRIntegral_eq_Gamma_mul_reg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:16:33.35755+00:00
-- url     : https://prove2.me/submissions/befedffd-714f-46eb-8b3c-bbda996d2153

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b z : ι → ℂ) :
    carlsonRIntegral t b z = Gamma (∑ i, b i) * regCarlsonRIntegral t b z := rfl
end DirichletTransform
