-- Prove2me | solution 1 for ProbabilityTheory.hasFDerivAt_mvBetaMonomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:56:06.526159+00:00
-- url     : https://prove2.me/submissions/13b9373e-aaaa-4bd7-a97b-7445c0161068

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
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
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Classical
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
namespace ProbabilityTheory
theorem _root_.solution {u : ι → ℝ} (hu : ∀ i, 0 < u i) (b : ι → ℂ) :
    HasFDerivAt (fun c : ι → ℂ ↦ ∏ i, (u i : ℂ) ^ (c i - 1))
      (∑ i, ((Complex.log (u i : ℂ) * ∏ j, (u j : ℂ) ^ (b j - 1)) •
        (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ))) b := by
  classical
  let p : ι → ((ι → ℂ) →L[ℂ] ℂ) :=
    fun i ↦ (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)
  let g : ι → (ι → ℂ) → ℂ := fun i c ↦ (u i : ℂ) ^ (c i - 1)
  let g' : ι → (ι → ℂ) →L[ℂ] ℂ := fun i ↦
    ((u i : ℂ) ^ (b i - 1) * Complex.log (u i : ℂ)) • p i
  have hg i : HasFDerivAt (g i) (g' i) b := by
    have hproj : HasFDerivAt (fun c : ι → ℂ ↦ c i) (p i) b := (p i).hasFDerivAt
    have hsub : HasFDerivAt (fun c : ι → ℂ ↦ c i - 1) (p i) b := hproj.sub_const 1
    have h0 : (u i : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hu i).ne'
    simpa [g, g', mul_comm] using hsub.const_cpow (Or.inl h0)
  have hprod :=
    HasFDerivAt.finsetProd (u := (Finset.univ : Finset ι)) (fun i _ ↦ hg i)
  refine hprod.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [g, g', p, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod_erase :
      (∏ j, (u j : ℂ) ^ (b j - 1)) =
        (u i : ℂ) ^ (b i - 1) *
          ∏ j ∈ Finset.univ.erase i, (u j : ℂ) ^ (b j - 1) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ (u j : ℂ) ^ (b j - 1))
      (Finset.mem_univ i)).symm
  rw [hprod_erase]
  ring
end ProbabilityTheory
