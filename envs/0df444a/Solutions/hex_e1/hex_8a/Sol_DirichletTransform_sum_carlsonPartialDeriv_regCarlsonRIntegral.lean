-- Prove2me | solution 1 for DirichletTransform.sum_carlsonPartialDeriv_regCarlsonRIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:20:45.491322+00:00
-- url     : https://prove2.me/submissions/cceafdc6-3397-4c78-b735-032b56aaed0c

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Theorems.hex_1c.hex_d4.Thm_DirichletTransform_regCarlsonRIntegral_eq_sum_update_add_one
public import Theorems.hex_15.hex_61.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonRIntegral


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (t : ℂ) {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    (hz : z ∈ carlsonRVariableDomain) :
    ∑ i, carlsonPartialDeriv i (regCarlsonRIntegral t b) z =
      t * regCarlsonRIntegral (t - 1) b z := by
  simp_rw [carlsonPartialDeriv_regCarlsonRIntegral t hb hz, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  exact (regCarlsonRIntegral_eq_sum_update_add_one (t - 1) hb hz).symm
end DirichletTransform
