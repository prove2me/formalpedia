-- Prove2me | solution 1 for DirichletTransform.TwoVariable.affine_pair_ne_zero_of_mem_TVariableDomain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:49.583931+00:00
-- url     : https://prove2.me/submissions/7cf6f9e3-1b8f-46f3-a065-12fddcd04c18

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Definitions.hex_89.hex_c4.Def_Carlson_TwoVariable_T
public import Theorems.hex_ce.hex_6b.Thm_DirichletTransform_carlsonAffineForm_ne_zero_of_mem_carlsonTVariableDomain


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution
    {x y : ℂ} (hxy : TVariableDomain x y)
    {u : Fin 2 → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) :
    carlsonAffineForm (pair x y) u ≠ 0 :=
  carlsonAffineForm_ne_zero_of_mem_carlsonTVariableDomain hxy hu
end DirichletTransform.TwoVariable
