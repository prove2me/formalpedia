-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.polar_measure_product_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:59:47.065629+00:00
-- url     : https://prove2.me/submissions/b2233e14-6573-4110-ae87-959d38aefa6e

import Definitions.hex_60.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KdMeasImageProd
import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_2f.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_ContinuousMatrixExpCompact
import Theorems.hex_25.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_polarSet_product_eq
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_continuous_toM
import Theorems.hex_f6.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_jac_continuous
import Theorems.hex_1b.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_lintegral_muPolar
import Theorems.hex_d0.hex_4f.Thm_ReciprocityTheory_ChartRestriction_DS_polarM_isClosedEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {B : Set (KCo ε)} {C : Set (PCoord ε → ℂ)}
    (hA : MeasurableSet (expImageOfCompact B)) (hC : MeasurableSet C) :
    muPolar ε (polSet (B ×ˢ C)) = (∫⁻ z in C, ENNReal.ofReal (Jac z)) * dk ε (expImageOfCompact B) := by
  have hemb : MeasurableEmbedding (intMuCD_pM ε) :=
    (show Topology.IsClosedEmbedding (intMuCD_pM ε) from polarM_isClosedEmbedding ε).measurableEmbedding
  set T := intMuCD_pM ε '' (expImageOfCompact B ×ˢ C) with hTdef
  have hT : MeasurableSet T := hemb.measurableSet_image.2 (hA.prod hC)
  have hc : Continuous (intMuCD_eM ε) := continuous_toM ε
  have hm : Measurable (intMuCD_eM ε) := hc.measurable
  have hmem : ∀ k z, intMuCD_pM ε (k, z) ∈ T ↔ k ∈ expImageOfCompact B ∧ z ∈ C := fun k z =>
    (show Function.Injective (intMuCD_pM ε) from polarM_injective ε).mem_set_image
  have hJ : Measurable (fun z : PCoord ε → ℂ => ENNReal.ofReal (Jac z)) :=
    ENNReal.measurable_ofReal.comp (jac_continuous ε).measurable
  rw [polarSet_product_eq, ← lintegral_indicator_one (hm hT)]
  have e1 : ∀ g : UJ ε, ((intMuCD_eM ε) ⁻¹' T).indicator 1 g =
      T.indicator (1 : (Fin n → Fin n → ℂ) → ENNReal) (toM g) := fun g => rfl
  simp_rw [e1]
  rw [lintegral_muPolar ε _ (measurable_one.indicator hT)]
  have e2 : ∀ k : KG ε, (∫⁻ z, T.indicator (1 : (Fin n → Fin n → ℂ) → ENNReal) (intMuCD_pM ε (k, z)) *
      ENNReal.ofReal (Jac z)) = (expImageOfCompact B).indicator (fun _ => ∫⁻ z in C, ENNReal.ofReal (Jac z)) k := by
    intro k
    by_cases hk : k ∈ expImageOfCompact B
    · rw [Set.indicator_of_mem hk, ← lintegral_indicator hC]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ C
      · have : intMuCD_pM ε (k, z) ∈ T := (hmem k z).2 ⟨hk, hz⟩
        rw [Set.indicator_of_mem this, Set.indicator_of_mem hz, Pi.one_apply, one_mul]
      · have : intMuCD_pM ε (k, z) ∉ T := fun h => hz ((hmem k z).1 h).2
        rw [Set.indicator_of_notMem this, Set.indicator_of_notMem hz, zero_mul]
    · rw [Set.indicator_of_notMem hk]
      refine (lintegral_congr fun z => ?_).trans lintegral_zero
      have : intMuCD_pM ε (k, z) ∉ T := fun h => hk ((hmem k z).1 h).1
      rw [Set.indicator_of_notMem this, zero_mul]
  exact (lintegral_congr fun k => e2 k).trans (lintegral_indicator_const hA _)
end ReciprocityTheory.ChartRestriction.DS
