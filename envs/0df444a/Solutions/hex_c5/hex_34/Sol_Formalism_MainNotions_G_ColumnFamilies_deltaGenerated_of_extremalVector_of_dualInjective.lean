-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.deltaGenerated_of_extremalVector_of_dualInjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:24:44.158036+00:00
-- url     : https://prove2.me/submissions/bc1910c4-b6fe-40c0-8c24-7321b982d9b7

import Definitions.hex_c0.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientIrreducibleGeneratedByHighestWeigh
import Definitions.hex_41.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntriesBetweenExtremeHighest
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_82.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DividedPowerReverseDividedPowerEqSelf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_b8.Thm_Formalism_MainNotions_G_GLWeightTheory_delta_integral_enveloping_stable
import Theorems.hex_ff.hex_34.Thm_Formalism_MainNotions_G_GLWeightTheory_integral_enveloping_preserves_submodule
import Theorems.hex_ab.hex_61.Thm_Formalism_MainNotions_G_GLWeightTheory_lattice_weight_components_mem
import Theorems.hex_84.hex_2a.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_component_decomposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (hExt : LowestWeightExtremalVector) (hLow : DualFunctionalInjectiveOnLowestWeightSpace) : DeltaGeneratedByLowestWeightVector := by
  intro p _ O _ _ _ _ S n V _ _ _ _ E mu v v' hI hv' hnorm
  have : CharZero (KK O) := charZero_of_injective_algebraMap (IsFractionRing.injective O (KK O))
  obtain ⟨hL1, hL2⟩ := hLow p O S n V E mu v v' hI hv'
  obtain ⟨w, hwD, hww, u, hu, huw⟩ := hExt p O S n V E mu v hI
  have hst := delta_integral_enveloping_stable (O := O) E v
  have h1 : (1 : KK O) ∈ v' '' (Delta (O := O) E v : Set V) := by
    rw [hnorm]; exact ⟨1, map_one _⟩
  obtain ⟨y, hyD, hy1⟩ := h1
  obtain ⟨y0, F, f, hlF, hy0, hf, he⟩ := weight_component_decomposition E hI.1.2.2 (lowWt mu) y
  have hy0D : y0 ∈ Delta (O := O) E v := lattice_weight_components_mem E _ hst (lowWt mu) F hlF y0 f hy0 hf (he ▸ hyD)
  have hv0 : v' y0 = 1 := by
    rw [he, map_add, map_sum, Finset.sum_eq_zero, add_zero] at hy1
    · exact hy1
    · intro nu hnu
      exact hL2 nu (fun e => hlF (e ▸ hnu)) (f nu) (hf nu hnu)
  have hwc : v' w ∈ Set.range (algebraMap O (KK O)) := by
    rw [← hnorm]; exact ⟨w, hwD, rfl⟩
  obtain ⟨c, hc⟩ := hwc
  have hw : w = c • y0 := by
    have h0 : w - (v' w) • y0 = 0 := by
      apply hL1 _ (Submodule.sub_mem _ hww (Submodule.smul_mem _ _ hy0))
      rw [map_sub, map_smul, hv0, smul_eq_mul, mul_one, sub_self]
    rw [← algebraMap_smul (KK O) c y0, hc]
    exact sub_eq_zero.1 h0
  refine ⟨y0, hy0D, hy0, hv0, le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro x ⟨u', hu', rfl⟩
    have : u' v = c • (u' * u) y0 := by
      rw [← huw, hw, ← algebraMap_smul (KK O) c y0, map_smul, map_smul, algebraMap_smul, Module.End.mul_apply]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u' * u, Submonoid.mul_mem _ hu' hu, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro x ⟨u', hu', rfl⟩
    exact integral_enveloping_preserves_submodule hst hu' y0 hy0D
end Formalism.MainNotions.G.ColumnFamilies
