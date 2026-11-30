-- Prove2me | solution 1 for DirichletTransform.TwoVariable.carlsonRPolynomialNumerator_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:34:03.683722+00:00
-- url     : https://prove2.me/submissions/2f78f2b5-14b0-428d-abcc-9fa856aaa3cb

module
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Theorems.hex_0e.hex_8e.Thm_DirichletTransform_TwoVariable_carlsonAffinePolynomial_pair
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
public import Theorems.hex_c3.hex_5c.Thm_DirichletTransform_coeff_carlsonPowerPolynomial
public import Theorems.hex_dc.hex_b8.Thm_DirichletTransform_coeff_carlsonPowerPolynomial_eq_zero_of_sum_ne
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
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (n : ℕ) (b₀ b₁ x y : ℂ) :
    carlsonRPolynomialNumerator n (pair b₀ b₁) (pair x y) =
      carlsonRPolynomialNumerator₂ n b₀ b₁ x y := by
  unfold carlsonRPolynomialNumerator carlsonRPolynomialNumerator₂
  let p := carlsonPowerPolynomial n (pair x y)
  calc
    ∑ m ∈ p.support,
        (m.multinomial : ℂ) * m.prod (fun i e ↦ pair x y i ^ e) *
          ∏ i, (ascPochhammer ℂ (m i)).eval (pair b₀ b₁ i) =
      ∑ m ∈ p.support, p.coeff m *
          ∏ i, (ascPochhammer ℂ (m i)).eval (pair b₀ b₁ i) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hmdeg : m.sum (fun _ e ↦ e) = n := by
          by_contra hne
          exact (MvPolynomial.mem_support_iff.mp hm)
            (coeff_carlsonPowerPolynomial_eq_zero_of_sum_ne n (pair x y) m hne)
        rw [coeff_carlsonPowerPolynomial]
        simp [hmdeg]
    _ = (AddMonoidAlgebra.coeff p).sum (fun m c ↦ c *
          ∏ i, (ascPochhammer ℂ (m i)).eval (pair b₀ b₁ i)) := by
      rw [MvPolynomial.sum_def]
    _ = _ := by
      let weight : (Fin 2 →₀ ℕ) → ℂ := fun m ↦
        ∏ i, (ascPochhammer ℂ (m i)).eval (pair b₀ b₁ i)
      let L : ((Fin 2 →₀ ℕ) →₀ ℂ) →ₗ[ℂ] ℂ :=
        Finsupp.lsum ℂ (fun m ↦ LinearMap.mulRight ℂ (weight m))
      change L (AddMonoidAlgebra.coeff p) = _
      dsimp [p]
      rw [carlsonPowerPolynomial, carlsonAffinePolynomial_pair, add_pow]
      have hcoeff : AddMonoidAlgebra.coeff
          (∑ m ∈ Finset.range (n + 1),
            (MvPolynomial.C x * MvPolynomial.X 0) ^ m *
              (MvPolynomial.C y * MvPolynomial.X 1) ^ (n - m) *
                (n.choose m : MvPolynomial (Fin 2) ℂ)) =
          ∑ m ∈ Finset.range (n + 1), AddMonoidAlgebra.coeff
            ((MvPolynomial.C x * MvPolynomial.X 0) ^ m *
              (MvPolynomial.C y * MvPolynomial.X 1) ^ (n - m) *
                (n.choose m : MvPolynomial (Fin 2) ℂ)) := by
        ext d
        simp
      rw [hcoeff, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro m hm
      rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.C_mul_X_eq_monomial,
        MvPolynomial.monomial_pow, MvPolynomial.monomial_pow,
        MvPolynomial.monomial_mul]
      rw [show (n.choose m : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C (n.choose m : ℂ) by rfl,
        mul_comm, MvPolynomial.C_mul_monomial]
      change L (Finsupp.single _ _) = _
      rw [Finsupp.lsum_single]
      have hi0 : ((m • Finsupp.single (0 : Fin 2) 1 +
          (n - m) • Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ)) 0 = m := by simp
      have hi1 : ((m • Finsupp.single (0 : Fin 2) 1 +
          (n - m) • Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ)) 1 = n - m := by simp
      simp only [LinearMap.mulRight_apply, weight, pair, Fin.prod_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hi0, hi1]
      ring
end DirichletTransform.TwoVariable
