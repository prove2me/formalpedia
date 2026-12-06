-- Prove2me | solution 1 for GlobalTheory.Unfold.GenusRows.rel_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:57:55.811116+00:00
-- url     : https://prove2.me/submissions/215141e1-18a4-4c8b-b96b-51639cdf5971

import Mathlib
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_94.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrincipleStatement
import Definitions.hex_ae.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsComplementUnitaryMulActionLocalInnerDatumStatement
import Definitions.hex_f5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryComplementMovesLocalTermsWithDataStatement
import Definitions.hex_28.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumEqOfSameLatticeStatement
import Definitions.hex_36.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAtBasePointOfFramesStatement
import Definitions.hex_c4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnfoldingGenusWeightsSumToMassStatement
import Definitions.hex_98.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTermLatticeBaseFramesOfBasePointStatement
import Definitions.hex_bd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataOfTermLatticeAndOrbitsStatement
import Definitions.hex_31.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRelevantPairStatement
import Definitions.hex_63.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowWeightsLocalOrbitsSumEqGenusMass
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_23.hex_d2.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_smul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e1.hex_75.Thm_GlobalTheory_LocOver_OrbitUniq_change
import Theorems.hex_bb.hex_c4.Thm_GlobalTheory_T_exists_complementUnitary_mulAction_localInnerDatum
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs Formalism.FourierDecayAlt GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.GenusRows
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Formalism.MainNotions.S.Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : Formalism.MainNotions.S.Loc.HermSp M V}
  {r k : ℕ} {P : Formalism.MainNotions.S.LocNG.FPair H r}
namespace GlobalTheory.Unfold.GenusRows
theorem _root_.solution (hM : M.OK) (hk : Module.finrank E V = k + 2 * r + 1)
    (hR : P.RelG (Formalism.MainNotions.S.LocNG.theta M)) {a b c : Formalism.MainNotions.S.LocNG.Datum P}
    (h1 : Formalism.MainNotions.S.LocNG.Datum.Rel a b) (h2 : Formalism.MainNotions.S.LocNG.Datum.Rel b c) :
    Formalism.MainNotions.S.LocNG.Datum.Rel a c := by
  obtain ⟨act, hmv, -⟩ := GlobalTheory.T.exists_complementUnitary_mulAction_localInnerDatum M hM H r k P hk hR
  obtain ⟨g, hg, hm⟩ := h1
  obtain ⟨g', hg', hm'⟩ := h2
  have e1 : act.smul ⟨g, hg⟩ a = b := (hmv ⟨g, hg⟩ a b).1 hm
  have e2 : act.smul ⟨g', hg'⟩ b = c := (hmv ⟨g', hg'⟩ b c).1 hm'
  refine ⟨((⟨g', hg'⟩ : P.UW0) * ⟨g, hg⟩ : P.UW0).1, ((⟨g', hg'⟩ : P.UW0) * ⟨g, hg⟩ : P.UW0).2,
    (hmv _ a c).2 ?_⟩
  letI := act
  rw [← e2, ← e1]
  change ((⟨g', hg'⟩ : P.UW0) * ⟨g, hg⟩) • a = (⟨g', hg'⟩ : P.UW0) • ((⟨g, hg⟩ : P.UW0) • a)
  exact mul_smul _ _ a
end GlobalTheory.Unfold.GenusRows
