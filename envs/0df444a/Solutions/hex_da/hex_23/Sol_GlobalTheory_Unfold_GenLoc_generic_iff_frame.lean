-- Prove2me | solution 1 for GlobalTheory.Unfold.GenLoc.generic_iff_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:57:44.20543+00:00
-- url     : https://prove2.me/submissions/80aab2a4-82ab-4497-a442-64b92945e690

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_e1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitriangularFrameChangeLocalScalings
import Definitions.hex_1c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnsignedLocalTermRowLatticeIsTerm
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_5f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermDefectEqOfLatticeEqStatement
import Definitions.hex_36.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAtBasePointOfFramesStatement
import Definitions.hex_dd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsGenericTermIffNoLocalDefectBaseFrames
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_15.hex_53.Thm_Formalism_L2_SG_Pf_bbTie_holds
import Theorems.hex_bc.hex_eb.Thm_Formalism_L2_SG_Pf_big_block_function_holds
import Theorems.hex_d7.hex_b1.Thm_Formalism_L2_SG_Pf_m_plus_independent
import Theorems.hex_fe.hex_f4.Thm_Formalism_L2_SG_TermDef_const_of_mk
import Theorems.hex_53.hex_af.Thm_Formalism_L2_SG_TermLoc_genIffLocBB_of
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.GenLoc
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Unfold.GenLoc
theorem _root_.solution {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word} (Z : LocDat D) (t : TauC Y u u') :
    t.generic ↔ ∀ p, ¬ locBBne Z p t.lam (lf D (X.Fu u)) t.frame (Tu D u) (Tu D u') := by
  have hG := genIffLocBB_of Z (Formalism.L2.SG.Pf.bbTie_holds D Z) u u' (Formalism.L2.SG.Pf.big_block_function_holds D u u')
    (fun F0 Λ F' => Formalism.L2.SG.Pf.m_plus_independent _ _ _ _)
  have hR : IsRowLat D (X.Fu u) t.lam := (Y.rowsOK u).1 _ t.mem
  have hf : ∀ p (x y : Formalism.L2.SG.TermDef.Carrier (Formalism.L2.SG.TermDef.PD D t.lam (lf D (X.Fu u)) u')),
      Formalism.L2.SG.TermDef.Rel t.lam (lf D (X.Fu u)) (Formalism.L2.SG.TermDef.PD D t.lam (lf D (X.Fu u)) u') x y →
      locBBne Z p t.lam (lf D (X.Fu u)) x.1 (Tu D u) (Tu D u') =
        locBBne Z p t.lam (lf D (X.Fu u)) y.1 (Tu D u) (Tu D u') := by
    intro p x y hxy
    apply propext
    have e1 := Formalism.L2.SG.Pf.bbTie_holds D Z u u' (X.Fu u) t.lam x.1 hR x.2
      (Formalism.L2.SG.Pf.m_plus_independent _ _ _ _) p
    have e2 := Formalism.L2.SG.Pf.bbTie_holds D Z u u' (X.Fu u) t.lam y.1 hR y.2
      (Formalism.L2.SG.Pf.m_plus_independent _ _ _ _) p
    refine e1.symm.trans (Iff.trans ?_ e2)
    unfold Formalism.L2.SG.Saturated.BBneF
    exact exists_congr fun P => and_congr_right fun _ =>
      Formalism.L2.SG.Pf.big_block_function_holds D u u' (X.Fu u) t.lam hR P x y hxy
  unfold GTerm.generic GTerm.frame
  rw [hG (X.Fu u) (Y.what₂ u) (Y.rowsOK u) (GTerm.toTerm t)]
  unfold GTerm.toTerm
  refine forall_congr' fun p => not_congr ?_
  unfold locBBneT
  exact (Formalism.L2.SG.TermDef.const_of_mk
    (fun x : Formalism.L2.SG.TermDef.Carrier (Formalism.L2.SG.TermDef.PD D t.lam (lf D (X.Fu u)) u') =>
      locBBne Z p t.lam (lf D (X.Fu u)) x.1 (Tu D u) (Tu D u')) (hf p) (Quot.out_eq _)).to_iff
end GlobalTheory.Unfold.GenLoc
