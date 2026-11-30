-- Prove2me | solution 1 for DirichletTransform.shiftedComplexKernelIntegral_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:35:37.307558+00:00
-- url     : https://prove2.me/submissions/a54f5ac8-d228-4043-a2ff-a5db9c188ea5

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
public import Definitions.hex_61.hex_b8.Def_Dirichlet_Transform_Parametric
public import Theorems.hex_7b.hex_71.Thm_DirichletTransform_analyticOnNhd_complexSimplexTangentDeriv
public import Theorems.hex_f7.hex_43.Thm_DirichletTransform_contDiffNearStdSimplex_complexKernel
public import Theorems.hex_70.hex_fa.Thm_DirichletTransform_complexSimplexTangentDeriv_eq_real
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_9d.hex_44.Thm_DirichletTransform_ContDiffNearStdSimplex_tangentDeriv
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_02.hex_b6.Thm_DirichletTransform_regDirichletIntegral_tangent_ibp
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_1c.hex_a1.Thm_ProbabilityTheory_regDirichletIntegral_congr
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
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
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



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution
    {W : Set ((κ → ℂ) × (ι → ℂ))} (hWo : IsOpen W)
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (z : κ → ℂ) (hW : ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W) (i : ι) (l : List {j : ι // j ≠ i})
    {b : ι → ℂ} (hb : ∀ k, (l.length : ℝ) + 2 < (b k).re) :
    shiftedComplexKernelIntegral i l H (b, z) =
      regDirichletIntegral b (fun u => H (z, fun k => (u k : ℂ))) := by
  induction l generalizing H b with
  | nil => rfl
  | cons j l ih =>
      have hshift (k : ι) : (l.length : ℝ) + 2 < ((b + Pi.single (j : ι) 1 : ι → ℂ) k).re := by
        have hk := hb k
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hk
        by_cases hkj : k = j
        · subst k; simp; linarith
        · simpa [Pi.single_eq_of_ne hkj] using (by linarith : (l.length : ℝ) + 2 < (b k).re)
      have hshift' (k : ι) :
          (l.length : ℝ) + 2 < ((b + Pi.single (j : ι) 1 - Pi.single i 1 : ι → ℂ) k).re := by
        by_cases hki : k = i
        · subst k
          have hk := hb i
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hk
          simp [Pi.single_eq_of_ne j.property.symm]
          linarith
        · simpa [Pi.single_eq_of_ne hki] using hshift k
      rw [shiftedComplexKernelIntegral, ih hH hshift',
        ih (analyticOnNhd_complexSimplexTangentDeriv hH j i) hshift]
      have hf := contDiffNearStdSimplex_complexKernel hWo hH z hW 1
      have hdiff : ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
          DifferentiableAt ℝ (fun u => H (z, fun k => (u k : ℂ))) u := by
        obtain ⟨V, hV, hsub, hfV⟩ := hf
        intro u hu
        exact (hfV.contDiffAt (hV.mem_nhds (hsub hu))).differentiableAt (by simp)
      have hcont : ContinuousOn
          (stdSimplexTangentDeriv (j : ι) i (fun u => H (z, fun k => (u k : ℂ))))
          (Convexity.StdSimplex.coordinateSet ℝ ι) :=
        (hf.tangentDeriv j i).continuousOn
      have hIBP := regDirichletIntegral_tangent_ibp i j (b + Pi.single (j : ι) 1)
        (fun k => lt_of_le_of_lt
          (by have := Nat.cast_nonneg (α := ℝ) l.length; linarith : (2 : ℝ) ≤ l.length + 2)
          (hshift k)) hdiff hcont
      rw [add_sub_cancel_right] at hIBP
      have heq := regDirichletIntegral_congr (b + Pi.single (j : ι) 1)
        (fun u hu => complexSimplexTangentDeriv_eq_real hH z (hW u hu) j i)
      rw [heq]
      change _ - regDirichletIntegral (b + Pi.single (j : ι) 1)
        (fun u => fderiv ℝ (fun v => H (z, fun k => (v k : ℂ))) u
          (Pi.single (j : ι) 1 - Pi.single i 1)) = _
      rw [hIBP]
      ring
end DirichletTransform
