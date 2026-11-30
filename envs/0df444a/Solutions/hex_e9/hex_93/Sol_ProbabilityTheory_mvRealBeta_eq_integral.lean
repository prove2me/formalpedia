-- Prove2me | solution 1 for ProbabilityTheory.mvRealBeta_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:04:27.312+00:00
-- url     : https://prove2.me/submissions/e6c47eb5-06ef-4d70-879a-77d2a55e7c2b

module
public import Definitions.hex_3f.hex_b8.Def_Dirichlet_Beta_Real
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Theorems.hex_0f.hex_32.Thm_ProbabilityTheory_lintegral_dirichletMonomial_eq_mvRealBeta
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_e0.hex_e6.Thm_ProbabilityTheory_mvRealBeta_pos
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal Classical
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
namespace ProbabilityTheory
theorem _root_.solution {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) :
    mvRealBeta b =
      ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, ∏ i, u i ^ (b i - 1) ∂stdSimplexMeasure := by
  symm
  rw [integral_eq_lintegral_of_nonneg_ae]
  · rw [lintegral_dirichletMonomial_eq_mvRealBeta hb]
    apply ENNReal.toReal_ofReal
    cases isEmpty_or_nonempty ι with
    | inl hι =>
        let _ := hι
        simp [mvRealBeta]
    | inr hι =>
        let _ := hι
        exact (mvRealBeta_pos hb).le
  · filter_upwards [ae_restrict_mem (μ := stdSimplexMeasure)
      (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet] with u hu
    exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hu.1 j) _
  · let g : (ι → ℝ) → ℝ := fun u =>
      ∏ i, ((ENNReal.ofReal (u i)) ^ (b i - 1)).toReal
    have hg : AEStronglyMeasurable g
        (stdSimplexMeasure.restrict (Convexity.StdSimplex.coordinateSet ℝ ι)) := by
      apply Measurable.aestronglyMeasurable
      dsimp only [g]
      fun_prop
    refine hg.congr ?_
    filter_upwards [ae_restrict_mem (μ := stdSimplexMeasure)
        (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet] with u hu
    apply Finset.prod_congr rfl
    intro i _
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (hu.1 i)]
end ProbabilityTheory
