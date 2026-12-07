-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrowthEntries.entries_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:54:07.541577+00:00
-- url     : https://prove2.me/submissions/4dc80ce7-d21a-4389-99c0-7274fc755375

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenLevel
import Definitions.hex_0f.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGrowthUniform
import Definitions.hex_d3.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjugateRationalEntriesBounded
import Theorems.hex_9f.hex_e9.Thm_GlobalTheory_CompanionTheory_GrowthEntries_norm_entry_le_toL
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_CompanionTheory_GrowthEntries_norm_toL_le_height
import Theorems.hex_eb.hex_70.Thm_GlobalTheory_CompanionTheory_GrowthEntries_norm_toL_inv_le_height
import Theorems.hex_f3.hex_89.Thm_GlobalTheory_CompanionTheory_GrowthEntries_norm_toL_mul_le_of_le
import Theorems.hex_7b.hex_de.Thm_GlobalTheory_CompanionTheory_GrowthEntries_gFin_mul
import Theorems.hex_1f.hex_f9.Thm_GlobalTheory_CompanionTheory_GrowthEntries_gFin_inv
import Theorems.hex_9c.hex_98.Thm_GlobalTheory_CompanionTheory_GrowthEntries_gFin_zpow
import Theorems.hex_d3.hex_ce.Thm_GlobalTheory_CompanionTheory_GrowthEntries_gInf_mul
import Theorems.hex_c4.hex_6e.Thm_GlobalTheory_CompanionTheory_GrowthEntries_gInf_inv
import Theorems.hex_37.hex_d0.Thm_GlobalTheory_CompanionTheory_GrowthEntries_gFin_splitCentre
import Theorems.hex_ee.hex_08.Thm_GlobalTheory_CompanionTheory_GrowthEntries_exists_bound_splitCentre
import Theorems.hex_7b.hex_6a.Thm_GlobalTheory_CompanionTheory_GrowthEntries_place_eq_norm_pInf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_35.hex_db.Thm_GlobalTheory_CompanionTheory_BoxBound_continuous_gFin
import Theorems.hex_4d.hex_ee.Thm_GlobalTheory_CompanionTheory_BoxBound_exists_height_bound
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GroundTheory.Automorphic
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrowthEntries
open GlobalTheory.CompanionTheory.BoxBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.GrowthEntries
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (g₀ : GA E a)
    (Q : Set (GA E a)), IsCompact Q → ∀ n₀ : ℕ, ∃ (Qf : Set (Af E)) (C : ℝ), IsCompact Qf ∧ 0 ≤ C ∧
      ∀ (y : GL (Fin a) (Cinf E)) (γ : GL (Fin a) E) (n : ℤ), |n| ≤ n₀ →
        (g₀ * infGL E a y)⁻¹ * (ratGL E a γ * splitCentre E a 1 ^ n) * (g₀ * infGL E a y) ∈ Q →
        ∀ i j, algebraMap E (Af E) (γ.val i j) ∈ Qf ∧ ∀ w : InfinitePlace E, w (γ.val i j) ≤ C * height y ^ 2 := by
  intro E _ _ _ a g₀ Q hQ n₀
  have hK : IsCompact ((fun q : GA E a => gFin g₀ * gFin q * (gFin g₀)⁻¹) '' Q) :=
    hQ.image ((continuous_const.mul continuous_gFin).mul continuous_const)
  have hent : ∀ i j : Fin a, Continuous fun g : GL (Fin a) (Af E) => g.val i j := fun i j =>
    (Units.continuous_val : Continuous fun g : GL (Fin a) (Af E) => (g.val : Matrix (Fin a) (Fin a) (Af E))).matrix_elem i j
  obtain ⟨B, hB0, hB⟩ := exists_height_bound (E := E) (a := a) hQ
  obtain ⟨Z, hZ0, hZ⟩ := exists_bound_splitCentre (E := E) (a := a) n₀
  set g1 : ℝ := ‖toL (gInf g₀).val‖ with hg1
  set g2 : ℝ := ‖toL ((gInf g₀)⁻¹).val‖ with hg2
  have hg10 : 0 ≤ g1 := norm_nonneg _
  have hg20 : 0 ≤ g2 := norm_nonneg _
  refine ⟨⋃ i, ⋃ j, (fun g : GL (Fin a) (Af E) => g.val i j) '' ((fun q : GA E a => gFin g₀ * gFin q * (gFin g₀)⁻¹) '' Q),
    (a : ℝ) ^ 5 * (g1 * g2 * B * Z),
    isCompact_iUnion fun i => isCompact_iUnion fun j => hK.image (hent i j),
    mul_nonneg (pow_nonneg (Nat.cast_nonneg a) 5) (mul_nonneg (mul_nonneg (mul_nonneg hg10 hg20) hB0) hZ0), ?_⟩
  intro y γ n hn hq i j
  set X : GA E a := g₀ * infGL E a y with hX
  set q : GA E a := X⁻¹ * (ratGL E a γ * splitCentre E a 1 ^ n) * X with hqdef
  have h1 : ratGL E a γ * splitCentre E a 1 ^ n = X * q * X⁻¹ := by
    rw [hqdef]; group
  have hfin : gFin (ratGL E a γ) = gFin g₀ * gFin q * (gFin g₀)⁻¹ := by
    have e1 : gFin X = gFin g₀ := by
      rw [hX, gFin_mul, show gFin (infGL E a y) = 1 from pFin_infGL y, mul_one]
    have e2 : gFin (splitCentre E a 1 ^ n) = 1 := by
      rw [gFin_zpow, gFin_splitCentre, _root_.one_zpow]
    have h := congrArg gFin h1
    rw [gFin_mul, e2, mul_one, gFin_mul, gFin_mul, gFin_inv, e1] at h
    exact h
  have hinf : gInf (ratGL E a γ) =
      gInf g₀ * y * gInf q * y⁻¹ * (gInf g₀)⁻¹ * gInf (splitCentre E a 1 ^ (-n)) := by
    have h2 : ratGL E a γ = X * q * X⁻¹ * splitCentre E a 1 ^ (-n) := by
      rw [← h1, _root_.zpow_neg, mul_inv_cancel_right]
    have e1 : gInf X = gInf g₀ * y := by
      rw [hX, gInf_mul, show gInf (infGL E a y) = y from pInf_infGL y]
    have h := congrArg gInf h2
    rw [gInf_mul, gInf_mul, gInf_mul, gInf_inv, e1] at h
    rw [h]
    group
  refine ⟨?_, fun w => ?_⟩
  · refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ?_⟩⟩
    exact ⟨gFin (ratGL E a γ), ⟨q, hq, hfin.symm⟩, rfl⟩
  · have hy := norm_toL_le_height y
    have hy' := norm_toL_inv_le_height y
    have hR : ‖toL (gInf q).val‖ ≤ B := (norm_toL_le_height _).trans (hB q hq)
    have hZn : ‖toL (gInf (splitCentre E a 1 ^ (-n))).val‖ ≤ Z := hZ (-n) (by rwa [abs_neg])
    have hM := norm_toL_mul_le_of_le (norm_toL_mul_le_of_le (norm_toL_mul_le_of_le
      (norm_toL_mul_le_of_le (norm_toL_mul_le_of_le (le_refl g1) hy) hR) hy') (le_refl g2)) hZn
    rw [← hinf] at hM
    rw [place_eq_norm_pInf]
    have he : ‖pInf E (algebraMap E (Ad E) (γ.val i j)) w‖ ≤ ‖toL (gInf (ratGL E a γ)).val‖ :=
      norm_entry_le_toL (gInf (ratGL E a γ)).val i j w
    refine he.trans (hM.trans_eq ?_)
    ring
end GlobalTheory.CompanionTheory.GrowthEntries
