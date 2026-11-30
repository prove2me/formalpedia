-- Prove2me | solution 1 for DirichletTransform.regDirichletIntegral_split_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:24:55.987136+00:00
-- url     : https://prove2.me/submissions/1b6f5c6d-9f23-4439-a5ce-b973dfa29e80

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_37.hex_80.Thm_DirichletTransform_slice_jacobian_exponent
public import Theorems.hex_8c.hex_f8.Thm_Complex_integrableOn_mvBetaMonomial
public import Theorems.hex_3a.hex_c5.Thm_Complex_prod_cpow_stdSimplexCoordMap_scale
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_2f.hex_7b.Thm_MeasureTheory_integral_stdSimplex_split_at
public import Theorems.hex_b7.hex_81.Thm_ProbabilityTheory_regDirichletIntegral_eq_prod_invGamma_mul
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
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


attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution [Nontrivial ι] (i : ι)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    {f : (ι → ℝ) → ℂ} (hf : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    regDirichletIntegral b f =
      regIncompleteMellin (b i) 1 (fun t =>
        (1 - (t : ℂ)) ^ (∑ q : {j : ι // j ≠ i}, b q - 1) *
          regDirichletIntegral (fun q : {j : ι // j ≠ i} => b q)
            (stdSimplexSlice i t f)) := by
  classical
  let b' : {j : ι // j ≠ i} → ℂ := fun q ↦ b q
  let c : ℂ := ∑ q : {j : ι // j ≠ i}, b q
  have hb' : b' ∈ mvBetaConvergent := fun q ↦ hb q
  have hint : IntegrableOn
      (fun u : ι → ℝ ↦ (∏ j, (u j : ℂ) ^ (b j - 1)) * f u)
      (Convexity.StdSimplex.coordinateSet ℝ ι) stdSimplexMeasure :=
    (Complex.integrableOn_mvBetaMonomial b hb).mul_continuousOn hf
      (Convexity.StdSimplex.isCompact_coordinateSet ℝ ι)
  rw [regDirichletIntegral_eq_prod_invGamma_mul,
    integral_stdSimplex_split_at i _ hint]
  have hinner : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (∫ v in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i},
        ((∏ k, ((stdSimplexCoordMap i (fun q ↦ (1 - t) * v q) k : ℝ) : ℂ) ^
          (b k - 1)) * f (stdSimplexCoordMap i (fun q ↦ (1 - t) * v q)))
          ∂stdSimplexMeasure) =
        ((t : ℂ) ^ (b i - 1) *
          (1 - t : ℂ) ^ (∑ q : {j : ι // j ≠ i}, (b q - 1))) *
          ∫ v in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i},
            (∏ q, (v q : ℂ) ^ (b q - 1)) * stdSimplexSlice i t f v
              ∂stdSimplexMeasure := by
    intro t ht
    calc
      _ = ∫ v in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i},
          ((t : ℂ) ^ (b i - 1) *
            (1 - t : ℂ) ^ (∑ q : {j : ι // j ≠ i}, (b q - 1))) *
              ((∏ q, (v q : ℂ) ^ (b q - 1)) * stdSimplexSlice i t f v)
            ∂stdSimplexMeasure := by
          apply setIntegral_congr_fun (Convexity.StdSimplex.isClosed_coordinateSet ℝ _).measurableSet
          intro v hv
          change
            (∏ k, ((stdSimplexCoordMap i (fun q ↦ (1 - t) * v q) k : ℝ) : ℂ) ^
                (b k - 1)) * f (stdSimplexCoordMap i (fun q ↦ (1 - t) * v q)) = _
          rw [prod_cpow_stdSimplexCoordMap_scale i b ht hv]
          simp only [stdSimplexSlice]
          ring
      _ = _ := by rw [integral_const_mul]
  have houter : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      ((1 - t) ^ (Fintype.card ι - 2)) •
          (∫ v in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i},
            ((∏ k, ((stdSimplexCoordMap i
              (fun q ↦ (1 - t) * v q) k : ℝ) : ℂ) ^ (b k - 1)) *
                f (stdSimplexCoordMap i (fun q ↦ (1 - t) * v q)))
              ∂stdSimplexMeasure) =
        (t : ℂ) ^ (b i - 1) * (1 - t : ℂ) ^ (c - 1) *
          ∫ v in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i},
            (∏ q, (v q : ℂ) ^ (b q - 1)) * stdSimplexSlice i t f v
              ∂stdSimplexMeasure := by
    filter_upwards [ae_restrict_of_ae
        (Ico_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 1)),
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t heq htIcc
    have ht : t ∈ Set.Ico (0 : ℝ) 1 := heq.mpr htIcc
    rw [hinner t ht]
    have hbase : (1 - (t : ℂ)) ≠ 0 := by
      intro hz
      apply ht.2.ne
      exact_mod_cast (sub_eq_zero.mp hz).symm
    rw [Complex.real_smul, Complex.ofReal_pow, ← Complex.cpow_natCast]
    push_cast
    calc
      (1 - t : ℂ) ^ ((Fintype.card ι - 2 : ℕ) : ℂ) *
          (((t : ℂ) ^ (b i - 1) *
            (1 - t : ℂ) ^ (∑ q : {j : ι // j ≠ i}, (b q - 1))) *
              ∫ v in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i},
                (∏ q, (v q : ℂ) ^ (b q - 1)) * stdSimplexSlice i t f v
                  ∂stdSimplexMeasure) =
          (t : ℂ) ^ (b i - 1) *
            ((1 - t : ℂ) ^ ((Fintype.card ι - 2 : ℕ) : ℂ) *
              (1 - t : ℂ) ^ (∑ q : {j : ι // j ≠ i}, (b q - 1))) *
                ∫ v in Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i},
                  (∏ q, (v q : ℂ) ^ (b q - 1)) * stdSimplexSlice i t f v
                    ∂stdSimplexMeasure := by ring
      _ = _ := by
        rw [← Complex.cpow_add _ _ hbase, slice_jacobian_exponent i b]
  rw [integral_congr_ae houter]
  unfold regIncompleteMellin
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  rw [mul_assoc]
  apply congrArg ((Gamma (b i))⁻¹ * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [regDirichletIntegral_eq_prod_invGamma_mul]
  dsimp only [c, b']
  ring
end DirichletTransform
