-- Prove2me | solution 1 for DirichletTransform.mul_carlsonPartialDeriv_add_mul_regCarlsonRSlit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:23:14.545509+00:00
-- url     : https://prove2.me/submissions/003de2d0-0f7e-41c2-a05d-bf26035f0d43

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
public import Theorems.hex_b3.hex_61.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonRSlit
public import Theorems.hex_ed.hex_5f.Thm_DirichletTransform_regCarlsonRSlit_eq_addDirichletUnit


set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i : ι) :
    z i * carlsonPartialDeriv i (regCarlsonRSlit t b) z + b i * regCarlsonRSlit t b z =
      b i * ((∑ j, b j) + t) * regCarlsonRSlit t (addDirichletUnit b i) z := by
  rw [carlsonPartialDeriv_regCarlsonRSlit t b hz]
  linear_combination b i * regCarlsonRSlit_eq_addDirichletUnit t b hz i
end DirichletTransform
