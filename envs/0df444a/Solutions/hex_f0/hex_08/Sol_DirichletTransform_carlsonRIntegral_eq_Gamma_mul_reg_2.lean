-- Prove2me | solution 2 for DirichletTransform.carlsonRIntegral_eq_Gamma_mul_reg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:42.227603+00:00
-- url     : https://prove2.me/submissions/81500acf-e659-4371-9a40-939a053fb972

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
theorem solution (t : ℂ) (b z : ι → ℂ) :
    carlsonRIntegral t b z = Gamma (∑ i, b i) * regCarlsonRIntegral t b z := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold carlsonRIntegral; try unfold Gamma; try unfold regCarlsonRIntegral; first | rfl | ring | abel | norm_num | simp_all | grind)
