-- Prove2me | solution 1 for P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__contiguous_81bb4893cdef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:07:45.634916+00:00
-- url     : https://prove2.me/submissions/8efcb4fb-0216-4571-861b-944910a082e9

module
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_54.hex_f5.Def_Carlson_TwoVariable_PolynomialDifferential
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_17.hex_b3.Thm_DirichletTransform_TwoVariable_pair_comp_swap
public import Theorems.hex_2c.hex_7b.Thm_DirichletTransform_TwoVariable_pair_one
public import Theorems.hex_9d.hex_2c.Thm_DirichletTransform_TwoVariable_pair_zero
public import Theorems.hex_d5.hex_a9.Thm_DirichletTransform_TwoVariable_sum_pair
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_44.hex_c5.Thm_ascPochhammer_eval_shift
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Complex.mvBeta_ofReal
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] DirichletTransform.TwoVariable.pair_comp_swap
attribute [local simp] DirichletTransform.TwoVariable.pair_one
attribute [local simp] DirichletTransform.TwoVariable.pair_zero
attribute [local simp] DirichletTransform.TwoVariable.sum_pair
attribute [local simp] DirichletTransform.carlsonAffineForm_perm
attribute [local simp] DirichletTransform.carlsonEulerPoissonOperator_self
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero_variables
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
attribute [local simp] DirichletTransform.sum_addDirichletUnit
attribute [local simp] DirichletTransform.sum_stdSimplexTangentVector
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex Polynomial Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (n : ℕ) (p q x y : ℂ) :
    (q - 1) * carlsonRPolynomialNumerator₂ (n + 1) p q x y +
      (n + 1 : ℂ) * (p + q + n) * x *
        carlsonRPolynomialNumerator₂ n (p + 1) (q - 1) x y =
      (q + n) * carlsonRPolynomialNumerator₂ (n + 1) (p + 1) (q - 1) x y := by
  have hboundary : (q - 1) * (ascPochhammer ℂ (n + 1)).eval q =
      (q + n) * (ascPochhammer ℂ (n + 1)).eval (q - 1) := by
    simpa only [sub_add_cancel, Nat.cast_add, Nat.cast_one, sub_add_add_cancel] using
      ascPochhammer_eval_shift (q - 1) (n + 1)
  simp only [carlsonRPolynomialNumerator₂, Finset.Nat.sum_antidiagonal_succ,
    Nat.choose_zero_right, Nat.cast_one, ascPochhammer_zero, eval_one, pow_zero, one_mul,
    mul_one, mul_add, mul_sum]
  rw [← mul_assoc, hboundary, mul_assoc]
  rw [add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro ij hij
  have hn : (n : ℂ) = ij.1 + ij.2 := by exact_mod_cast (mem_antidiagonal.mp hij).symm
  have hc : ((ij.1 : ℂ) + 1) * ((n + 1).choose (ij.1 + 1) : ℂ) =
      (n + 1 : ℂ) * (n.choose ij.1 : ℂ) := by
    exact_mod_cast (by simpa only [mul_comm] using
      (Nat.add_one_mul_choose_eq n ij.1).symm :
      (ij.1 + 1) * (n + 1).choose (ij.1 + 1) = (n + 1) * n.choose ij.1)
  have hp := congrArg (Polynomial.eval p) (ascPochhammer_succ_left ℂ ij.1)
  simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one] at hp
  have hq := ascPochhammer_eval_shift (q - 1) ij.2
  simp only [sub_add_cancel] at hq
  simp only [hp, ascPochhammer_succ_eval, pow_succ]
  rw [hn] at hc ⊢
  linear_combination
    ((n + 1).choose (ij.1 + 1) : ℂ) * p *
      (ascPochhammer ℂ ij.1).eval (p + 1) * x ^ (ij.1 + 1) * y ^ ij.2 * hq -
    (p + q + (ij.1 : ℂ) + ij.2) * (ascPochhammer ℂ ij.1).eval (p + 1) *
      (ascPochhammer ℂ ij.2).eval (q - 1) * x ^ (ij.1 + 1) * y ^ ij.2 * hc
end DirichletTransform.TwoVariable
