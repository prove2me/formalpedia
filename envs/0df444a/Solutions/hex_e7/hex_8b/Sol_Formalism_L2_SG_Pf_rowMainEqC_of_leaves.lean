-- Prove2me | solution 1 for Formalism.L2.SG.Pf.rowMainEqC_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:59:40.33271+00:00
-- url     : https://prove2.me/submissions/92e7168c-a24c-4ef5-9545-74b861de136e

import Mathlib
import Definitions.hex_39.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqClass
import Definitions.hex_19.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqAna
import Definitions.hex_f4.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqPoints
import Definitions.hex_55.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqNormOne
import Definitions.hex_4e.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqNormals
import Definitions.hex_18.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOf
import Definitions.hex_ae.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormChainLemmas
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_1e.hex_c0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormHSBlocks
import Definitions.hex_c8.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormChiNBi
import Definitions.hex_f9.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormExpSatHolds
import Definitions.hex_a2.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictPf
import Definitions.hex_90.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqVanish
import Definitions.hex_91.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqWire
import Theorems.hex_75.hex_20.Thm_Formalism_L2_SG_Pf_stepThmBPinnedG_of_bdat
import Theorems.hex_6e.hex_0b.Thm_Formalism_L2_SG_Pf_liftIotaEqC_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_8c.hex_04.Thm_Formalism_FourierDecayAlt_P_norm_chain
import Theorems.hex_f3.hex_5a.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_Gen_stepNormOneG_of
import Theorems.hex_c4.hex_a7.Thm_Formalism_L2_SG_NGCut_NormalInvariants_Gen_stepNormalsG_of
import Theorems.hex_43.hex_eb.Thm_Formalism_L2_SG_Pf_MainEqPoints_stepPointsG_of
import Theorems.hex_44.hex_fd.Thm_Formalism_L2_SG_Pf_MainEqVanish_stepTermVanishG_of_form
import Theorems.hex_35.hex_a9.Thm_Formalism_L2_SG_Pf_rowMainEqC_of_pinned
import Theorems.hex_39.hex_df.Thm_Formalism_L2_SG_Pf_stepClassG_of_liftIota


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.Pf.MainEqCut
  Formalism.L2.SG.Pf.MainEqSteps Formalism.L2.SG.Pf.MainEqClass Formalism.L2.SG.Pf.MainEqAna
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hI : Formalism.L2.SG.Pf.IotaDictC) (hNI : Formalism.L2.SG.NGCut.NormalInvariants.Gen.NmlInvG)
    (hNC : Formalism.L2.SG.NGCut.NormalInvariants.NormCount)
    (hOV : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
      Formalism.L2.SG.TermOp.KExpCut.OOVanish (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') (X := X))
    (hAt : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word)
      (t : Formalism.L2.SG.TermDef.Term D u u' (X.Fu u) (Y.what₂ u)), t.G ≠ 0 → t.relevant → ∃ w, t.atPt w)
    (hTi : TieOfCtx) (hB : StepChoiceConstantsC) (hE : StepPinExists) (hV : Formalism.L2.SG.Pf.MainEqVanish.FormGC)
    (hL : StepLocGenPinnedG) (hT : Formalism.L2.SG.Pf.BDat.StepThmBG) : RowMainEqC :=
  rowMainEqC_of_pinned Formalism.FourierDecayAlt.P.norm_chain (stepClassG_of_liftIota (liftIotaEqC_of hI))
    (Formalism.L2.SG.NGCut.NormalInvariants.Gen.stepNormalsG_of hNI hNC (Formalism.L2.SG.NGCut.LeadingMinorIntegrality.Gen.stepNormOneG_of hOV hAt))
    (Formalism.L2.SG.Pf.MainEqPoints.stepPointsG_of hOV hAt) (Formalism.L2.SG.NGCut.LeadingMinorIntegrality.Gen.stepNormOneG_of hOV hAt)
    hTi hB hE (Formalism.L2.SG.Pf.MainEqVanish.stepTermVanishG_of_form hV) hL (stepThmBPinnedG_of_bdat hT)
end Formalism.L2.SG.Pf
