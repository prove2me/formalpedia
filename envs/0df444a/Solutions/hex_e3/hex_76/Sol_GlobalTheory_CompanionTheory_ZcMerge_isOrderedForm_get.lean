-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZcMerge.isOrderedForm_get
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:12:56.95012+00:00
-- url     : https://prove2.me/submissions/279cb75b-cda7-4229-b67a-ca25d624c010

import Mathlib
import Definitions.hex_46.hex_3b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_LInjective
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_b9.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsMutualShuffleEq
import Definitions.hex_56.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCommonOrderedForm
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_a8.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsInterleaveSum
import Theorems.hex_a6.hex_8a.Thm_GlobalTheory_CompanionTheory_ZcMerge_fromA_toA
import Theorems.hex_90.hex_9f.Thm_GlobalTheory_CompanionTheory_ZcMerge_aPrecedes_of_precedes
import Theorems.hex_7f.hex_99.Thm_GlobalTheory_CompanionTheory_ZcMerge_map_toA_map_fromA
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1a.hex_8e.Thm_P2M_Formalism_L2_Indef_Tree_map_id__e509ab30fe6d
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZcMerge
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.ZcMerge
theorem _root_.solution {L : List (Comb.ASeg (CuspT k))} {𝔪 : Multiset (Segment k)}
    (hL : (L : Multiset (Comb.ASeg (CuspT k))) = 𝔪.map toA) (hO : Comb.AOrdered sNu L) :
    IsOrderedForm (L.map fromA).get 𝔪 := by
  constructor
  · rw [Fin.univ_val_map, List.ofFn_get, ← Multiset.map_coe, hL, Multiset.map_map]
    exact (Multiset.map_congr rfl fun Δ _ => fromA_toA Δ).trans (Multiset.map_id' 𝔪)
  · intro i j hij hp
    rw [Comb.AOrdered, ← map_toA_map_fromA L, List.pairwise_map] at hO
    exact List.pairwise_iff_get.1 hO i j hij (aPrecedes_of_precedes hp)
end GlobalTheory.CompanionTheory.ZcMerge
