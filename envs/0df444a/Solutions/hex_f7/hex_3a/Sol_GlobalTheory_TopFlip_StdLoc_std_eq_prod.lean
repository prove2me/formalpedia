-- Prove2me | solution 1 for GlobalTheory.TopFlip.StdLoc.std_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:43:52.272042+00:00
-- url     : https://prove2.me/submissions/c04c3a6a-380f-4bc0-a348-1e2a5386b3db

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_d2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAwayUnitOfPowEqOne
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DependenceFixed
import Definitions.hex_a6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFirstMemberEqProdLocalGridBases
import Theorems.hex_84.hex_b9.Thm_GlobalTheory_TopFlip_StdLoc_int_iff
import Theorems.hex_47.hex_81.Thm_GlobalTheory_TopFlip_StdLoc_unitChar_eq_prod
import Theorems.hex_3b.hex_14.Thm_GlobalTheory_TopFlip_StdLoc_inId_iff
import Theorems.hex_57.hex_f1.Thm_GlobalTheory_TopFlip_StdLoc_valuation_det_le
import Theorems.hex_3c.hex_c8.Thm_GlobalTheory_TopFlip_StdLoc_topL_map
import Theorems.hex_10.hex_d2.Thm_Formalism_FourierDecayAlt_P_A5x7_int_iff
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_19.hex_18.Thm_Formalism_L2_Ker_Seam_int_iff
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_35.hex_6e.Thm_Formalism_L2_SG_Pf_LatDict_int_iff
import Theorems.hex_ee.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_int_iff
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fd.hex_a2.Thm_GlobalTheory_StdFrames_mem_OA_iff
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopFlip
noncomputable section
open GlobalTheory GlobalTheory.TopFlip GlobalTheory.TopFlip.StdLoc
open GlobalTheory.StdPairCone GlobalTheory.LFun GlobalTheory.FunObj.Comparison₂
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (InId IsUnitDet unitChar stdFst)
variable {D : D7}
open Classical
namespace GlobalTheory.TopFlip.StdLoc
theorem _root_.solution (ν : (AE D)ˣ →* Circle) {e : AE D} {S : Finset (Pl D.host.E)} (he : IsIdemSum e S) (c : Pl D.host.E → ℕ)
    {a b : ℕ} (N : Matrix (Fin b) (Fin a) (EAf D)) (h0 : ∀ w ∉ S, ∀ i j, cpt (D := D) w (N i j) = 0) :
    (if IsIntM N ∧ ∀ i j, a ≤ i.1 → InId (∏ w ∈ S, w.asIdeal ^ c w) (N i j) then unitChar ν e (topL a N) else 0) =
      ∏ w ∈ S, if (∀ i j, ValuativeRel.valuation (Kw w) (N.map (cpt (D := D) w) i j) ≤ 1) ∧
          ∀ i j, a ≤ i.1 → N.map (cpt (D := D) w) i j ∈ cball (unifAt w ^ c w) then
        unitInd (locChar ν w) (topL a (N.map (cpt (D := D) w))).det else 0 := by
  have e1 : IsIntM N ↔ ∀ w ∈ S, ∀ i j, ValuativeRel.valuation (Kw w) (cpt (D := D) w (N i j)) ≤ 1 := by
    refine ⟨fun H w _ i j => (int_iff w _).1 ((mem_OA_iff _).1 (H i j) w), fun H i j => (mem_OA_iff _).2 fun w => ?_⟩
    by_cases hw : w ∈ S
    · exact (int_iff w _).2 (H w hw i j)
    · rw [h0 w hw]
      exact zero_mem _
  rw [Finset.prod_ite_zero]
  split_ifs with h1 h2 h2
  · rw [unitChar_eq_prod ν he _ fun w hw => ?_]
    · exact Finset.prod_congr rfl fun w _ => by rw [topL_map]
    · rw [topL_map]
      refine valuation_det_le fun i j => ?_
      unfold topL
      split_ifs
      · exact (h2 w hw).1 _ _
      · rw [map_zero]
        exact zero_le_one
  · exact absurd (fun w hw => ⟨e1.1 h1.1 w hw, fun i j hi => (inId_iff S c (h1.1 i j)).1 (h1.2 i j hi) w hw⟩) h2
  · have h3 := e1.2 fun w hw => (h2 w hw).1
    exact absurd ⟨h3, fun i j hi => (inId_iff S c (h3 i j)).2 fun w hw => (h2 w hw).2 i j hi⟩ h1
  · rfl
end GlobalTheory.TopFlip.StdLoc
