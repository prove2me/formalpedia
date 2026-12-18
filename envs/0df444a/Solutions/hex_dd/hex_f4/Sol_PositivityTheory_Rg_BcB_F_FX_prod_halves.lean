-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FX.prod_halves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:46:20.062354+00:00
-- url     : https://prove2.me/submissions/7a30112b-e5ee-4346-adc0-61619c6d7adb

import Definitions.hex_61.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_InertInSec
import Definitions.hex_b0.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ValEqCard
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfSubsetCpt
import Definitions.hex_57.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IsHeckeFsum
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_UnitLemma_Desc_FieldIdem_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
  PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F.Eig
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX
namespace PositivityTheory.Rg.BcB.F.FX
theorem _root_.solution {M : Type} [CommMonoid M] (n : ℕ) (F : Fin n → M)
    (hmid : ∀ k : Fin n, ¬ k.val < n / 2 → ¬ n - 1 - k.val < n / 2 → F k = 1) :
    ∏ k, F k = ∏ i : Fin (n / 2), F (loE n i) * F (hiE n i) := by
  have hdisj : Disjoint (Finset.univ.map (loE n)) (Finset.univ.map (hiE n)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 ha
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hb
    have e1 : a.val = i.val := by rw [← hi]; rfl
    have e2 : a.val = n - 1 - j.val := by rw [← hj]; rfl
    have := i.isLt; have := j.isLt
    omega
  have hsub : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      k ∉ Finset.univ.map (loE n) ∪ Finset.univ.map (hiE n) → F k = 1 := by
    intro k _ hk
    have hkl := k.isLt
    apply hmid k
    · intro h
      exact hk (Finset.mem_union_left _ (Finset.mem_map.2 ⟨⟨k.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩))
    · intro h
      refine hk (Finset.mem_union_right _ (Finset.mem_map.2 ⟨⟨n - 1 - k.val, h⟩, Finset.mem_univ _, Fin.ext ?_⟩))
      show n - 1 - (n - 1 - k.val) = k.val
      omega
  rw [← Finset.prod_subset (Finset.subset_univ _) hsub, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map,
    Finset.prod_mul_distrib]
end PositivityTheory.Rg.BcB.F.FX
