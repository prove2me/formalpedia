-- Prove2me | solution 1 for P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__secondQuadratic_080378b346e8
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:11:41.690369+00:00
-- url     : https://prove2.me/submissions/0c9ffe41-2613-436c-9b29-5da46f1c492c

module
public import Definitions.hex_d0.hex_0e.Def_Carlson_TwoVariable_Quadratic_Geometry
public import Definitions.hex_54.hex_f5.Def_Carlson_TwoVariable_PolynomialDifferential
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_4b.hex_b4.Def_Carlson_TwoVariable_Quadratic_Polynomial
public import Theorems.hex_4c.hex_16.Thm_P2M_DirichletTransform_TwoVariable_numerator__zero_right_63ab00459ba3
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
public import Theorems.hex_cd.hex_28.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__contiguous_81bb4893cdef
public import Theorems.hex_7f.hex_c5.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__smul_9d4fffdbead1
public import Theorems.hex_a7.hex_52.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__transform_f4676eb4ae3a
public import Theorems.hex_09.hex_64.Thm_P2M_DirichletTransform_TwoVariable_hasDerivAt_carlsonRPolynomialNumerator__translate_66f6bcc5ed2a
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_00.hex_8c.Thm_ascPochhammer_add_eval
public import Theorems.hex_d5.hex_b7.Thm_ascPochhammer_eval_double
public import Theorems.hex_ec.hex_42.Thm_ascPochhammer_eval_reflect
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


section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
private lemma eq_of_translate_sub_deriv_zero (F G : ℂ → ℂ → ℂ)
    (hzero : ∀ x, F x 0 = G x 0)
    (hd : ∀ x y w, HasDerivAt (fun t => F (x + t) (y + t) - G (x + t) (y + t)) 0 w)
    (x y : ℂ) : F x y = G x y := by
  have H := is_const_of_deriv_eq_zero (fun w => (hd x y w).differentiableAt)
    (fun w => (hd x y w).deriv) 0 (-y)
  simpa only [add_zero, add_neg_cancel, hzero, sub_self, sub_eq_zero] using H
private lemma hasDerivAt_numerator₂_quadratic_translate (n : ℕ) (p q x y w : ℂ) :
    HasDerivAt (fun t => carlsonRPolynomialNumerator₂ (n + 1) p q
      (arithmeticMeanSq (x + t) (y + t)) (geometricMeanSq (x + t) (y + t)))
      ((n + 1 : ℂ) * (p + q + n) *
        carlsonRPolynomialNumerator₂ n p q
          (arithmeticMeanSq (x + w) (y + w)) (geometricMeanSq (x + w) (y + w)) *
        (x + y + 2 * w)) w := by
  let d := ((x - y) / 2) ^ 2
  let s := fun t : ℂ => ((x + y) / 2 + t) ^ 2
  have hs : HasDerivAt s (x + y + 2 * w) w := by
    convert! (((hasDerivAt_id w).const_add ((x + y) / 2)).pow 2) using 1
    simp only [id_eq]
    ring
  have H := (hasDerivAt_carlsonRPolynomialNumerator₂_translate n p q 0 (-d) (s w)).comp w hs
  have hA (t : ℂ) : 0 + s t = arithmeticMeanSq (x + t) (y + t) := by
    dsimp [s, arithmeticMeanSq]; ring
  have hG (t : ℂ) : -d + s t = geometricMeanSq (x + t) (y + t) := by
    dsimp [d, s, geometricMeanSq]; ring
  simpa only [Function.comp_def, hA, hG] using! H
private lemma meanSq_zero_pow (n : ℕ) (x : ℂ) :
    4 ^ n * arithmeticMeanSq x 0 ^ n = x ^ (2 * n) := by
  rw [← mul_pow, pow_mul]
  congr 1
  dsimp [arithmeticMeanSq]
  ring
set_option maxRecDepth 2048 in
/-- Polynomial quadratic transformations before inserting redundant Pochhammer factors. -/
private theorem numerator₂_firstQuadratic (n : ℕ) (β x y : ℂ) :
    carlsonRPolynomialNumerator₂ (2 * n) β β x y =
        4 ^ n * (ascPochhammer ℂ n).eval β *
          carlsonRPolynomialNumerator₂ n (β + n) (1 / 2 - n)
            (arithmeticMeanSq x y) (geometricMeanSq x y) ∧
    carlsonRPolynomialNumerator₂ (2 * n + 1) β β x y =
        2 * 4 ^ n * (ascPochhammer ℂ (n + 1)).eval β * ((x + y) / 2) *
          carlsonRPolynomialNumerator₂ n (1 + β + n) (-1 / 2 - n)
            (arithmeticMeanSq x y) (geometricMeanSq x y) := by
  induction n generalizing β x y with
  | zero =>
    simp [carlsonRPolynomialNumerator₂, Finset.Nat.antidiagonal_succ]
    ring
  | succ n ih =>
    have heven (x y : ℂ) : carlsonRPolynomialNumerator₂ (2 * (n + 1)) β β x y =
        4 ^ (n + 1) * (ascPochhammer ℂ (n + 1)).eval β *
          carlsonRPolynomialNumerator₂ (n + 1) (β + (n + 1 : ℕ)) (1 / 2 - (n + 1 : ℕ))
            (arithmeticMeanSq x y) (geometricMeanSq x y) := by
      apply eq_of_translate_sub_deriv_zero
      · intro v
        rw [numerator₂_zero_right, geometricMeanSq, mul_zero, numerator₂_zero_right,
          show 2 * (n + 1) = (n + 1) + (n + 1) by omega,
          ascPochhammer_add_eval β (n + 1) (n + 1)]
        have H := meanSq_zero_pow (n + 1) v
        rw [show (n + 1) + (n + 1) = 2 * (n + 1) by omega]
        linear_combination
          -(ascPochhammer ℂ (n + 1)).eval β *
            (ascPochhammer ℂ (n + 1)).eval (β + (n + 1 : ℕ)) * H
      · intro u v w
        have hl := hasDerivAt_carlsonRPolynomialNumerator₂_translate (2 * n + 1) β β u v w
        have hr := (hasDerivAt_numerator₂_quadratic_translate n
          (β + (n + 1 : ℕ)) (1 / 2 - (n + 1 : ℕ)) u v w).const_mul
            (4 ^ (n + 1) * (ascPochhammer ℂ (n + 1)).eval β)
        convert! hl.sub hr using 1
        rw [(ih β (u + w) (v + w)).2]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, pow_succ]
        have hp : β + ((n : ℂ) + 1) = 1 + β + n := by ring
        have hq : (1 : ℂ) / 2 - ((n : ℂ) + 1) = -1 / 2 - n := by ring
        rw [hp, hq]
        ring
    refine ⟨heven x y, ?_⟩
    apply eq_of_translate_sub_deriv_zero
    · intro v
      rw [numerator₂_zero_right, geometricMeanSq, mul_zero, numerator₂_zero_right,
        show 2 * (n + 1) + 1 = ((n + 1) + 1) + (n + 1) by omega,
        ascPochhammer_add_eval β ((n + 1) + 1) (n + 1)]
      have hp : 1 + β + (n + 1 : ℕ) = β + ((n + 1) + 1 : ℕ) := by push_cast; ring
      rw [hp]
      have H := meanSq_zero_pow (n + 1) v
      simp only [add_zero]
      rw [show ((n + 1) + 1) + (n + 1) = 2 * (n + 1) + 1 by omega, pow_succ]
      linear_combination
        -(ascPochhammer ℂ ((n + 1) + 1)).eval β *
          (ascPochhammer ℂ (n + 1)).eval (β + ((n + 1) + 1 : ℕ)) * v * H
    · intro u v w
      have hl := hasDerivAt_carlsonRPolynomialNumerator₂_translate (2 * (n + 1)) β β u v w
      have hm : HasDerivAt (fun t : ℂ => ((u + t) + (v + t)) / 2) 1 w := by
        convert! (((hasDerivAt_id w).const_add u).add
          ((hasDerivAt_id w).const_add v)).div_const 2 using 1
        norm_num
      have hr := (hm.mul (hasDerivAt_numerator₂_quadratic_translate n
        (1 + β + (n + 1 : ℕ)) (-1 / 2 - (n + 1 : ℕ)) u v w)).const_mul
          (2 * 4 ^ (n + 1) * (ascPochhammer ℂ ((n + 1) + 1)).eval β)
      have hc := carlsonRPolynomialNumerator₂_contiguous n
        (β + (n + 1 : ℕ)) (1 / 2 - (n + 1 : ℕ))
          (arithmeticMeanSq (u + w) (v + w)) (geometricMeanSq (u + w) (v + w))
      convert! hl.sub hr using 1
      · funext t
        dsimp only [Pi.sub_apply, Pi.mul_apply]
        ring
      · rw [heven (u + w) (v + w)]
        simp only [ascPochhammer_succ_eval, Nat.cast_add, Nat.cast_mul,
          Nat.cast_one, Nat.cast_ofNat] at hc ⊢
        have hp : β + ((n : ℂ) + 1) + 1 = 1 + β + ((n : ℂ) + 1) := by ring
        have hq : (1 : ℂ) / 2 - ((n : ℂ) + 1) - 1 = -1 / 2 - ((n : ℂ) + 1) := by ring
        rw [hp, hq] at hc
        dsimp only [arithmeticMeanSq] at hc ⊢
        linear_combination
          4 * 4 ^ (n + 1) * (ascPochhammer ℂ n).eval β *
            (β + n) * (β + ((n : ℂ) + 1)) * hc
private lemma numerator₂_rotated_quadratic (n : ℕ) (p q x y : ℂ) :
    carlsonRPolynomialNumerator₂ n (1 - p - q - n) q
      (arithmeticMeanSq ((x + y) ^ 2) ((x - y) ^ 2))
      (geometricMeanSq ((x + y) ^ 2) ((x - y) ^ 2)) =
    4 ^ n * (-1 : ℂ) ^ n * carlsonRPolynomialNumerator₂ n p q
      (arithmeticMeanSq (x ^ 2) (y ^ 2)) (geometricMeanSq (x ^ 2) (y ^ 2)) := by
  have hA : arithmeticMeanSq ((x + y) ^ 2) ((x - y) ^ 2) =
      4 * arithmeticMeanSq (x ^ 2) (y ^ 2) := by dsimp [arithmeticMeanSq]; ring
  have hG : geometricMeanSq ((x + y) ^ 2) ((x - y) ^ 2) =
      4 * (arithmeticMeanSq (x ^ 2) (y ^ 2) - geometricMeanSq (x ^ 2) (y ^ 2)) := by
    dsimp [arithmeticMeanSq, geometricMeanSq]; ring
  rw [hA, hG, carlsonRPolynomialNumerator₂_smul,
    carlsonRPolynomialNumerator₂_transform n p q]
  rw [mul_assoc, ← mul_assoc ((-1 : ℂ) ^ n), ← mul_pow]
  simp
end DirichletTransform.TwoVariable
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution
    (n : ℕ) (β x y : ℂ) :
    (ascPochhammer ℂ n).eval (1 - 2 * β - 2 * n) *
        carlsonRPolynomialNumerator₂ n β β (x ^ 2) (y ^ 2) =
      (ascPochhammer ℂ n).eval β *
        carlsonRPolynomialNumerator₂ n (1 / 2 - β - n) (1 / 2 - β - n)
          ((x + y) ^ 2) ((x - y) ^ 2) := by
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · let γ : ℂ := 1 / 2 - β - (2 * m : ℕ)
    have hg : 1 - 2 * β - 2 * (2 * m : ℕ) = 2 * γ := by dsimp [γ]; push_cast; ring
    have hp : γ + m = 1 - (β + m) - (1 / 2 - m) - m := by
      dsimp [γ]; push_cast; ring
    have hr : γ + 1 / 2 = 1 - (β + m) - m := by dsimp [γ]; push_cast; ring
    change (ascPochhammer ℂ (2 * m)).eval (1 - 2 * β - 2 * (2 * m : ℕ)) *
      carlsonRPolynomialNumerator₂ (2 * m) β β (x ^ 2) (y ^ 2) =
      (ascPochhammer ℂ (2 * m)).eval β *
        carlsonRPolynomialNumerator₂ (2 * m) γ γ ((x + y) ^ 2) ((x - y) ^ 2)
    rw [hg, (numerator₂_firstQuadratic m β (x ^ 2) (y ^ 2)).1,
      (numerator₂_firstQuadratic m γ ((x + y) ^ 2) ((x - y) ^ 2)).1,
      hp, numerator₂_rotated_quadratic, ascPochhammer_eval_double,
      show 2 * m = m + m by omega, ascPochhammer_add_eval β m m, hr, ascPochhammer_eval_reflect]
    ring
  · let γ : ℂ := 1 / 2 - β - (2 * m + 1 : ℕ)
    have hg : 1 - 2 * β - 2 * (2 * m + 1 : ℕ) = 2 * γ := by dsimp [γ]; push_cast; ring
    have hp : 1 + γ + m = 1 - (1 + β + m) - (-1 / 2 - m) - m := by
      dsimp [γ]; push_cast; ring
    have hr : γ + 1 / 2 = 1 - (β + (m + 1 : ℕ)) - m := by dsimp [γ]; push_cast; ring
    have hM : (((x + y) ^ 2 + (x - y) ^ 2) / 2 : ℂ) = 2 * ((x ^ 2 + y ^ 2) / 2) := by ring
    change (ascPochhammer ℂ (2 * m + 1)).eval (1 - 2 * β - 2 * (2 * m + 1 : ℕ)) *
      carlsonRPolynomialNumerator₂ (2 * m + 1) β β (x ^ 2) (y ^ 2) =
      (ascPochhammer ℂ (2 * m + 1)).eval β *
        carlsonRPolynomialNumerator₂ (2 * m + 1) γ γ ((x + y) ^ 2) ((x - y) ^ 2)
    have hd : (ascPochhammer ℂ (2 * m + 1)).eval (2 * γ) =
        2 * 4 ^ m * (ascPochhammer ℂ (m + 1)).eval γ *
          (ascPochhammer ℂ m).eval (γ + 1 / 2) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_eval_double, ascPochhammer_succ_eval]
      push_cast
      ring
    rw [hg, (numerator₂_firstQuadratic m β (x ^ 2) (y ^ 2)).2,
      (numerator₂_firstQuadratic m γ ((x + y) ^ 2) ((x - y) ^ 2)).2,
      hp, numerator₂_rotated_quadratic, hd,
      show 2 * m + 1 = (m + 1) + m by omega, ascPochhammer_add_eval β (m + 1) m,
      hr, ascPochhammer_eval_reflect, hM]
    have hparam : β + (m + 1 : ℕ) = 1 + β + m := by push_cast; ring
    rw [hparam]
    ring
end DirichletTransform.TwoVariable
