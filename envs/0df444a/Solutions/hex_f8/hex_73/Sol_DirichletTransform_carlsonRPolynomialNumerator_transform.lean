-- Prove2me | solution 1 for DirichletTransform.carlsonRPolynomialNumerator_transform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:42:44.858246+00:00
-- url     : https://prove2.me/submissions/2c3c9b42-5b6c-41a7-bf98-14aefc64be5a

module
public import Definitions.hex_cd.hex_63.Def_Carlson_RPolynomial_Binomial
public import Definitions.hex_c1.hex_ae.Def_Carlson_RPolynomial_Differential
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
public import Theorems.hex_2e.hex_7d.Thm_DirichletTransform_carlsonRPolynomialNumerator_const
public import Theorems.hex_c5.hex_cf.Thm_DirichletTransform_carlsonRPolynomialNumerator_single
public import Theorems.hex_1c.hex_81.Thm_Complex_ascPochhammer_eval_split_reflection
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
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_c4.hex_9d.Thm_DirichletTransform_hasDerivAt_carlsonRPolynomialNumerator_update_succ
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


section
open Complex Finset
open scoped Classical
@[expose] public section
noncomputable section CarlsonRPolynomial
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι] in
private lemma carlsonRTransformVariables_update {i j : ι} (hji : j ≠ i)
    (z : ι → ℂ) (w : ℂ) :
    carlsonRTransformVariables i (Function.update z j w) =
      Function.update (carlsonRTransformVariables i z) j (z i - w) := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [carlsonRTransformVariables, hji.symm]
  · by_cases hkj : k = j
    · subst k
      simp [carlsonRTransformVariables, hji, hji.symm]
    · simp [carlsonRTransformVariables, hki, hkj, hji.symm]
private lemma carlsonRTransformParameters_addDirichletUnit
    (n : ℕ) {i j : ι} (hji : j ≠ i) (b : ι → ℂ) :
    carlsonRTransformParameters n i (addDirichletUnit b j) =
      addDirichletUnit (carlsonRTransformParameters (n + 1) i b) j := by
  have hs : (∑ k, addDirichletUnit b j k) = (∑ k, b k) + 1 := by
    simp only [addDirichletUnit, sum_update_of_mem (mem_univ j), sdiff_singleton_eq_erase]
    rw [← sum_erase_add univ b (mem_univ j)]
    ring
  funext k
  by_cases hki : k = i
  · subst k
    simp only [addDirichletUnit] at hs
    simp only [carlsonRTransformParameters, Function.update_self, addDirichletUnit,
      Function.update_of_ne hji.symm, hs, Nat.cast_add, Nat.cast_one]
    ring
  · by_cases hkj : k = j
    · subst k
      simp [carlsonRTransformParameters, addDirichletUnit, hji]
    · simp [carlsonRTransformParameters, addDirichletUnit, hki, hkj]
private lemma eq_const_of_update_eq (f : (ι → ℂ) → ℂ) (i : ι)
    (hf : ∀ j, j ≠ i → ∀ z w, f (Function.update z j w) = f z) (z : ι → ℂ) :
    f z = f (fun _ => z i) := by
  have H (s : Finset ι) : ∀ v : ι → ℂ, (∀ k ∉ s, v k = z i) →
      (∀ k ∈ s, k ≠ i) → f v = f (fun _ => z i) := by
    induction s using Finset.induction_on with
    | empty =>
      intro v hv _
      have heq : v = fun _ => z i := funext fun k => hv k (by simp)
      rw [heq]
    | @insert j s hjs ih =>
      intro v hv hs
      rw [← hf j (hs j (mem_insert_self _ _)) v (z i)]
      apply ih
      · intro k hk
        by_cases hkj : k = j
        · subst k; simp
        · rw [Function.update_of_ne hkj]
          exact hv k (by simp [hkj, hk])
      · exact fun k hk => hs k (mem_insert_of_mem hk)
  apply H (univ.erase i) z
  · intro k hk
    have hki : k = i := by simpa using hk
    rw [hki]
  · intro k hk
    exact (mem_erase.mp hk).1
end DirichletTransform
end CarlsonRPolynomial
end
end

set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (i : ι) (b z : ι → ℂ) :
    carlsonRPolynomialNumerator n b z =
      (-1 : ℂ) ^ n * carlsonRPolynomialNumerator n
        (carlsonRTransformParameters n i b) (carlsonRTransformVariables i z) := by
  induction n generalizing b z with
  | zero => simp
  | succ n ih =>
    let b' := carlsonRTransformParameters (n + 1) i b
    let F := fun z => carlsonRPolynomialNumerator (n + 1) b z -
      (-1 : ℂ) ^ (n + 1) * carlsonRPolynomialNumerator (n + 1) b'
        (carlsonRTransformVariables i z)
    have hder (j : ι) (hji : j ≠ i) (v : ι → ℂ) (w : ℂ) :
        HasDerivAt (fun t => F (Function.update v j t)) 0 w := by
      have hleft : HasDerivAt
          (fun t => carlsonRPolynomialNumerator (n + 1) b (Function.update v j t))
          ((n + 1 : ℂ) * b j * carlsonRPolynomialNumerator n (addDirichletUnit b j)
            (Function.update v j w)) w := by
        simpa only [Function.update_self, Function.update_idem] using
          hasDerivAt_carlsonRPolynomialNumerator_update_succ n j b (Function.update v j w)
      have hright : HasDerivAt
          (fun t => carlsonRPolynomialNumerator (n + 1) b'
            (Function.update (carlsonRTransformVariables i v) j t))
          ((n + 1 : ℂ) * b' j * carlsonRPolynomialNumerator n (addDirichletUnit b' j)
            (Function.update (carlsonRTransformVariables i v) j (v i - w))) (v i - w) := by
        simpa only [Function.update_self, Function.update_idem] using
          hasDerivAt_carlsonRPolynomialNumerator_update_succ n j b'
            (Function.update (carlsonRTransformVariables i v) j (v i - w))
      have H := hleft.sub ((hright.comp w
        ((hasDerivAt_const w (v i)).sub (hasDerivAt_id w))).const_mul ((-1 : ℂ) ^ (n + 1)))
      change HasDerivAt (fun t => carlsonRPolynomialNumerator (n + 1) b (Function.update v j t) -
        (-1 : ℂ) ^ (n + 1) * carlsonRPolynomialNumerator (n + 1) b'
          (carlsonRTransformVariables i (Function.update v j t))) 0 w
      simp_rw [carlsonRTransformVariables_update hji]
      apply H.congr_deriv
      rw [ih (addDirichletUnit b j) (Function.update v j w),
        carlsonRTransformParameters_addDirichletUnit n hji,
        carlsonRTransformVariables_update hji]
      simp only [b', carlsonRTransformParameters, Function.update_of_ne hji, pow_succ]
      ring
    have hupdate : ∀ j, j ≠ i → ∀ v w, F (Function.update v j w) = F v := by
      intro j hji v w
      have H := is_const_of_deriv_eq_zero (fun t => (hder j hji v t).differentiableAt)
        (fun t => (hder j hji v t).deriv) w (v j)
      simpa only [Function.update_eq_self] using H
    have hT : carlsonRTransformVariables i (fun _ : ι => z i) = Pi.single i (z i) := by
      funext j
      simp [carlsonRTransformVariables, Pi.single_apply]
    have hbase : F (fun _ => z i) = 0 := by
      dsimp only [F]
      rw [carlsonRPolynomialNumerator_const, hT, carlsonRPolynomialNumerator_single]
      have href := ascPochhammer_eval_split_reflection (∑ j, b j)
        (m := 0) (n := n + 1) (Nat.zero_le _)
      simp only [Nat.sub_zero, ascPochhammer_zero, Polynomial.eval_one, mul_one] at href
      simp only [b', carlsonRTransformParameters, Function.update_self]
      rw [href]
      ring
    apply sub_eq_zero.mp
    change F z = 0
    rw [eq_const_of_update_eq F i hupdate z, hbase]
end DirichletTransform
