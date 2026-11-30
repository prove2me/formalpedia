-- Prove2me | solution 1 for MeasureTheory.lintegral_stdSimplex_split_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:51:03.55254+00:00
-- url     : https://prove2.me/submissions/ae588cbe-c60d-4016-8d82-29f50145b43c

module
public import Definitions.hex_8b.hex_9a.Def_StdSimplexMeasure_Integral_Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_c1.hex_f4.Def_StdSimplexMeasure_PositiveSimplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_ce.hex_65.Def_StdSimplexMeasure_Integral_Slicing
public import Theorems.hex_a9.hex_74.Thm_MeasureTheory_volume_preserving_funSplitAt
public import Theorems.hex_34.hex_aa.Thm_MeasureTheory_lintegral_posSimplex_inner_slice
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_81.hex_6f.Thm_MeasureTheory_lintegral_stdSimplex_eq_lintegral_freeCoords
public import Theorems.hex_95.hex_21.Thm_image_posSimplex_funSplitAt
public import Theorems.hex_fc.hex_63.Thm_measurableSet_posSimplex
public import Theorems.hex_c3.hex_72.Thm_measurableSet_posSimplexSlices
public import Theorems.hex_55.hex_4f.Thm_preimage_posSimplexSlices_eq_empty_of_not_mem
public import Theorems.hex_80.hex_34.Thm_preimage_posSimplexSlices_of_mem
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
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


section
open Fintype (card)
public section
noncomputable section StdSimplexIntegral
namespace MeasureTheory
open Measure MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
open scoped Classical
private theorem lintegral_posSimplex_split
    {α : Type*} [Fintype α] (i : α) (g : (α → ℝ) → ENNReal) (hg : Measurable g) :
    ∫⁻ x in posSimplex α 1, g x =
      ∫⁻ t in Set.Icc (0 : ℝ) 1,
        ∫⁻ y in posSimplex {j : α // j ≠ i} (1 - t),
          g ((Homeomorph.funSplitAt ℝ i).symm (t, y)) := by
  let e := Homeomorph.funSplitAt ℝ i
  let G : ℝ × ({j : α // j ≠ i} → ℝ) → ENNReal := fun p => g (e.symm p)
  have hmp := volume_preserving_funSplitAt i
  have hset : e '' posSimplex α 1 = posSimplexSlices i 1 :=
    image_posSimplex_funSplitAt i 1
  calc
    ∫⁻ x in posSimplex α 1, g x =
        ∫⁻ p in posSimplexSlices i 1, G p ∂volume.prod volume := by
      rw [← hset]
      convert (hmp.restrict_image_emb e.measurableEmbedding
        (posSimplex α 1)).lintegral_comp_emb e.measurableEmbedding G using 1
      apply lintegral_congr
      intro x
      exact congrArg g (e.symm_apply_apply x).symm
    _ = ∫⁻ t, ∫⁻ y, (posSimplexSlices i 1).indicator G (t, y) := by
      rw [← lintegral_indicator (measurableSet_posSimplexSlices i 1)]
      exact lintegral_prod _ ((hg.comp e.symm.measurable).indicator
        (measurableSet_posSimplexSlices i 1)).aemeasurable
    _ = ∫⁻ t in Set.Icc (0 : ℝ) 1,
        ∫⁻ y in posSimplex {j : α // j ≠ i} (1 - t),
          g (e.symm (t, y)) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
        rw [← lintegral_indicator (measurableSet_posSimplex _ _)]
        apply lintegral_congr
        intro y
        have hy : ((t, y) ∈ posSimplexSlices i 1 ↔
            y ∈ posSimplex {j : α // j ≠ i} (1 - t)) := by
          exact Set.ext_iff.mp (preimage_posSimplexSlices_of_mem i 1 t ht) y
        simp only [Set.indicator_apply]
        simp [hy, G]
      · simp only [Set.indicator_apply, ht, ↓reduceIte]
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [] with y
        have hy : (t, y) ∉ posSimplexSlices i 1 := by
          intro hmem
          have : y ∈ Prod.mk t ⁻¹' posSimplexSlices i 1 := hmem
          rw [preimage_posSimplexSlices_eq_empty_of_not_mem i 1 t ht] at this
          exact this
        simp [hy]
end MeasureTheory
end StdSimplexIntegral
end
end

set_option autoImplicit true
@[expose] public section
open Fintype (card)
public section
noncomputable section
open MeasureTheory
open Measure MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
open scoped Classical
namespace MeasureTheory
theorem _root_.solution
    (i : ι) [Nontrivial ι] (f : (ι → ℝ) → ENNReal) (hf : Measurable f) :
    ∫⁻ u in Convexity.StdSimplex.coordinateSet ℝ ι, f u ∂stdSimplexMeasure =
      ∫⁻ t in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal ((1 - t) ^ (card ι - 2)) *
          ∫⁻ v in Convexity.StdSimplex.coordinateSet ℝ {j // j ≠ i},
            f (stdSimplexCoordMap i (fun j ↦ (1 - t) * v j)) ∂stdSimplexMeasure := by
  obtain ⟨j, hji⟩ := exists_ne i
  rw [lintegral_stdSimplex_eq_lintegral_freeCoords j]
  change (∫⁻ x in posSimplex {q : ι // q ≠ j} 1,
    f (stdSimplexCoordMap j x)) = _
  rw [lintegral_posSimplex_split (⟨i, hji.symm⟩ : {q : ι // q ≠ j})]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae
        (Ico_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 1)),
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t heq htIcc
    have htIco : t ∈ Set.Ico (0 : ℝ) 1 := by
      exact heq.mpr htIcc
    convert lintegral_posSimplex_inner_slice i j hji.symm t htIco f using 1
    congr
    funext q
    apply Subsingleton.elim
    funext q
    apply Subsingleton.elim
    funext y
    congr
    funext a b
    apply Subsingleton.elim
  · exact hf.comp (continuous_stdSimplexCoordMap j).measurable
end MeasureTheory
