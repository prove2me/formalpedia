-- Prove2me | solution 1 for DirichletTransform.mul_carlsonPartialDeriv_add_mul_regCarlsonLSlit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:54:37.330156+00:00
-- url     : https://prove2.me/submissions/01ce04a4-c078-4be4-9754-cf8d838b29a6

module
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
public import Theorems.hex_64.hex_19.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonLSlit
public import Theorems.hex_eb.hex_61.Thm_DirichletTransform_regCarlsonLSlit_eq_addDirichletUnit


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
    z i * carlsonPartialDeriv i (regCarlsonLSlit t b) z + b i * regCarlsonLSlit t b z =
      b i * ((∑ j, b j) + t) * regCarlsonLSlit t (addDirichletUnit b i) z +
        b i * regCarlsonRSlit t (addDirichletUnit b i) z := by
  rw [carlsonPartialDeriv_regCarlsonLSlit t b hz]
  linear_combination b i * regCarlsonLSlit_eq_addDirichletUnit t b hz i
end DirichletTransform
