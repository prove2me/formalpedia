-- Prove2me | solution 1 for GlobalTheory.ClassRank.span_map_weyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T06:08:20.695503+00:00
-- url     : https://prove2.me/submissions/2aeac671-e2fa-49b7-9aae-4343efb2d1b3

import Mathlib
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_91.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRepsSurjective
import Definitions.hex_c0.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_DuCount
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_3a.hex_fc.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsRec
import Definitions.hex_ac.hex_2b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_SelfDualAtColLevel
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
import Definitions.hex_2a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroOfSetting
import Theorems.hex_48.hex_23.Thm_Formalism_GradedWeylDivisibility_lclosedeq_applyWord_map
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_36.hex_9d.Thm_Formalism_L2_G_Model_sw_weyl_map
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.L2.G.Model
noncomputable section
open GlobalTheory GlobalTheory.ClassRank
namespace GlobalTheory.ClassRank
theorem _root_.solution (O : Type) [CommRing O] (k : ℕ) (ν : Fin k → ℕ) {ι : Type}
    (b : Module.Basis ι ℤ (weyl ℤ k k le_rfl ν)) :
    Submodule.span O (Set.range fun i => MvPolynomial.map (Int.castRingHom O) (b i : MvPolynomial (Fin k × Fin k) ℤ)) =
      weyl O k k le_rfl ν := by
  let f : weyl ℤ k k le_rfl ν →ₗ[ℤ] MvPolynomial (Fin k × Fin k) O :=
    (map (Int.castRingHom O) : MvPolynomial (Fin k × Fin k) ℤ →+* MvPolynomial (Fin k × Fin k) O).toIntAlgHom.toLinearMap.comp
      (Submodule.subtype _)
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact sw_weyl_map (Int.castRingHom O) le_rfl ν _ (b i).2
  · show Submodule.span O (Set.range fun w => applyWord O w (hw O (le_refl k) ν)) ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    show applyWord O w (hw O (le_refl k) ν) ∈ _
    have hmem : applyWord ℤ w (hw ℤ (le_refl k) ν) ∈ weyl ℤ k k le_rfl ν := Submodule.subset_span ⟨w, rfl⟩
    have hsp : (⟨_, hmem⟩ : weyl ℤ k k le_rfl ν) ∈ Submodule.span ℤ (Set.range b) := by
      rw [b.span_eq]; trivial
    have h2 := Submodule.mem_map_of_mem (f := f) hsp
    rw [Submodule.map_span, ← Set.range_comp] at h2
    rw [← lclosedeq_hw_map (Int.castRingHom O) (le_refl k) ν, lclosedeq_applyWord_map]
    exact Submodule.span_le_restrictScalars ℤ O _ h2
end GlobalTheory.ClassRank
