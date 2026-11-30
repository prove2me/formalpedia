-- Prove2me | solution 1 for DirichletTransform.regDirichletIntegral_mvPolynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:09:59.428197+00:00
-- url     : https://prove2.me/submissions/7202c883-dfd9-4301-a291-68cb1c29270c

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_c8.hex_c0.Thm_DirichletTransform_regDirichletIntegral_monomial
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_ab.hex_a1.Thm_ProbabilityTheory_integrableOn_regDirichletDensity_mul
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private lemma eval_MvPolynomial_eq_sum_monomials (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    p.eval x = ∑ m ∈ p.support, p.coeff m * ∏ i, x i ^ m i := by
  calc
    p.eval x = MvPolynomial.eval x
        (∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m)) := by
          rw [← MvPolynomial.as_sum p]
    _ = ∑ m ∈ p.support, MvPolynomial.eval x
        (MvPolynomial.monomial m (p.coeff m)) := MvPolynomial.eval_sum _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [MvPolynomial.eval_monomial, m.prod_fintype]
      simp
end DirichletTransform
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (b : ι → ℂ) (hb : b ∈ mvBetaConvergent)
    (p : MvPolynomial ι ℂ) :
    regDirichletIntegral b (fun u : ι → ℝ ↦ p.eval fun i ↦ (u i : ℂ)) =
      regDirichletMvPolynomialTransform p b := by
  unfold regDirichletIntegral regDirichletMvPolynomialTransform
  simp_rw [eval_MvPolynomial_eq_sum_monomials p, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m hm
    have hfun : (fun u : ι → ℝ ↦ regDirichletDensity b u *
        (p.coeff m * ∏ i, (u i : ℂ) ^ m i)) =
        fun u ↦ p.coeff m * (regDirichletDensity b u * ∏ i, (u i : ℂ) ^ m i) := by
      funext u
      ring
    rw [hfun]
    rw [integral_const_mul]
    change p.coeff m * regDirichletIntegral b
      (fun u : ι → ℝ ↦ ∏ i, (u i : ℂ) ^ m i) = _
    rw [regDirichletIntegral_monomial hb (m : ι → ℕ)]
  · intro m hm
    exact integrableOn_regDirichletDensity_mul b hb
      (by fun_prop)
end DirichletTransform
