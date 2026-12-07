-- Prove2me | solution 1 for GlobalTheory.Unfold.TermLocal.local_data_of_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:47:23.30017+00:00
-- url     : https://prove2.me/submissions/351b80ac-de62-4b18-bce9-2fa43531f1c7

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_c0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OverOfIsTermOver
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalAutomorphismLocalExtensionMovesLatticesStatement
import Definitions.hex_36.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAtBasePointOfFramesStatement
import Definitions.hex_1c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnsignedLocalTermRowLatticeIsTerm
import Definitions.hex_11.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataGlobalTermIndependentOfRepresentativeStatement
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_71.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermDatumOrbitUniqueStatement
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTermLocalTermMoveOfIsometryStatement
import Definitions.hex_f1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataOfTermLatticeAndOrbits
import Theorems.hex_37.hex_7e.Thm_GlobalTheory_Unfold_TermLocal_tri_map
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_Unfold_TermLocal_tri_trans
import Theorems.hex_61.hex_32.Thm_GlobalTheory_Unfold_TermLocal_isTerm_move
import Theorems.hex_3c.hex_2a.Thm_GlobalTheory_Unfold_TermLocal_tri_adapt_loc
import Theorems.hex_5b.hex_5d.Thm_GlobalTheory_Unfold_TermLocal_isLattice_gmap
import Theorems.hex_33.hex_1e.Thm_GlobalTheory_Unfold_TermLocal_finrank_Vp_eq
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_a4.hex_62.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_isLattice_gmap
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_07.hex_b0.Thm_Formalism_L2_SG_Closed_TermEqIff_holds
import Theorems.hex_0e.hex_81.Thm_Formalism_L2_SG_Pf_StabShape_move
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_cd.hex_83.Thm_Formalism_MainNotions_OnePlaceEstimates_GridOK_exists
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f2.hex_da.Thm_GlobalTheory_LocOver_Check_move_one
import Theorems.hex_39.hex_60.Thm_GlobalTheory_LocOver_Check_over_move_iff
import Theorems.hex_02.hex_cb.Thm_GlobalTheory_LocOver_Check_over_of_isTermOver
import Theorems.hex_b3.hex_55.Thm_GlobalTheory_LocOver_MoveTerm_isTerm_move
import Theorems.hex_05.hex_83.Thm_GlobalTheory_LocOver_SameDC_isTerm_move
import Theorems.hex_58.hex_9d.Thm_GlobalTheory_LocOver_SameDC_tri_map
import Theorems.hex_7a.hex_24.Thm_GlobalTheory_LocOver_SameDC_tri_trans
import Theorems.hex_f5.hex_c6.Thm_GlobalTheory_LocOver_locU_isTerm
import Theorems.hex_9e.hex_64.Thm_GlobalTheory_LocSame_tri_map
import Theorems.hex_e9.hex_60.Thm_GlobalTheory_LocSame_tri_trans
import Theorems.hex_d6.hex_3e.Thm_GlobalTheory_LoopC_PairMove_move
import Theorems.hex_55.hex_ef.Thm_GlobalTheory_RatLocMove_finrank_Vp_eq
import Theorems.hex_3d.hex_e9.Thm_GlobalTheory_T_exists_datum_of_two_congruent_frames
import Theorems.hex_58.hex_4f.Thm_GlobalTheory_T_localData_globalTerm_independent_of_representative
import Theorems.hex_52.hex_2b.Thm_GlobalTheory_T_rationalAutomorphism_local_extension_moves_lattices
import Theorems.hex_a7.hex_97.Thm_GlobalTheory_T_term_at_base_point_of_frames
import Theorems.hex_2d.hex_05.Thm_GlobalTheory_T_term_datum_orbit_unique
import Theorems.hex_b1.hex_8a.Thm_GlobalTheory_Unfold_Model_ext_unitary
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
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.TermLocal
variable {D : D7}
namespace GlobalTheory.Unfold.TermLocal
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS), Based Z FP (Tu D u) (Tu D u') F F' → (∀ p, (FP p).RelG (LocNG.theta (Z.M p))) → ∀ (t : TauC Y u u') (Λ : LV D), TG F F' t Λ → ∃ y : Dat Z FP, LocOver Λ y ∧ ∀ p d, GlobalTheory.LocOver.Over (FP p) d (GlobalTheory.LocOver.locU Z p t.toTerm.lam (lf D (X.Fu u)) (Quot.out t.toTerm.cls).1 (Tu D u) (Tu D u')) ↔ LocNG.Datum.Rel d (y p) := by
  intro D X Y u u' F F' w hZ hG Z FP hB hRel t Λ hTG
  obtain ⟨hExt, -, hlat, -⟩ := GlobalTheory.T.rationalAutomorphism_local_extension_moves_lattices D X Y u u' F F' w hZ hG Z FP hB hRel
  have hGt : t.G ≠ 0 := (GlobalTheory.T.term_at_base_point_of_frames D X Y u u' F F' w hZ hG t Λ hTG).1
  obtain ⟨g, hgF, hgF', hΛ⟩ := hTG
  have hrow : IsRowLat D (X.Fu u) t.lam := (Y.rowsOK u).1 t.lam t.mem
  have hPD : Formalism.L2.SG.TermDef.PD D t.lam (lf D (X.Fu u)) u' t.frame := t.rep.2.2.2.2
  have hGv : Gval (lf D (X.Fu u)) t.frame ≠ 0 := by rwa [Formalism.L2.SG.Pf.SatGram.gterm_G Y t] at hGt
  choose gp hgp using fun p => (hExt g p).exists
  have hu : ∀ p, LocNG.IsUnitary (locH Z p) (gp p) := fun p => GlobalTheory.Unfold.Model.ext_unitary hgF.1 (hgp p)
  have hτ := fun p => GlobalTheory.LocOver.locU_isTerm D Z u u' (X.Fu u) t.lam hrow t.frame hPD hGv p
  have hex : ∀ p, ∃ d, LocNG.IsTermOver (FP p) d
      (GlobalTheory.LocOver.move (gp p) (GlobalTheory.LocOver.locU Z p t.lam (lf D (X.Fu u)) t.frame (Tu D u) (Tu D u'))) := by
    intro p
    refine GlobalTheory.T.exists_datum_of_two_congruent_frames (Z.M p) (Z.agree p).1 (locH Z p) D.R.rS (FP p) _
      (isTerm_move (locH Z p) (gp p) _ (hu p) (hτ p).1) (hB p).2.2.1.symm (hB p).2.2.2.symm ?_ ?_
    · rw [(hB p).1]
      exact tri_adapt_loc Z p g _ _ (gp p) hgF (hgp p)
    · rw [(hB p).2.1]
      exact tri_trans (tri_adapt_loc Z p g _ _ (gp p) hgF' (hgp p))
        (tri_map (gp p).toLinearMap (hτ p).2)
  choose y hy using hex
  refine ⟨y, ⟨?_, fun p => ⟨_, hy p, ?_⟩⟩, fun p d => ?_⟩
  · rw [hΛ]; exact isLattice_gmap g _ hrow.1.1
  · show LocNG.img (gp p) (lattice₂ D Z.M p t.lam) = _
    rw [hΛ, hlat g p (gp p) t.lam (hgp p)]
  · have hDC : Formalism.L2.SG.TermDef.DCRel t.lam (lf D (X.Fu u)) t.frame (Quot.out t.toTerm.cls).1 :=
      (Formalism.L2.SG.Closed.TermEqIff_holds D u u' (X.Fu u) t.lam hrow ⟨t.frame, hPD⟩ (Quot.out t.toTerm.cls)).1
        (Quot.out_eq t.toTerm.cls).symm
    refine (GlobalTheory.T.localData_globalTerm_independent_of_representative D Z u u' (X.Fu u) t.lam hrow t.frame (Quot.out t.toTerm.cls).1 hPD
      (Quot.out t.toTerm.cls).2 hGv hDC p (FP p) (hRel p) d).symm.trans ?_
    refine (GlobalTheory.LocOver.Check.over_move_iff (FP p) d _ (gp p) (hu p)).symm.trans ?_
    constructor
    · intro h
      exact GlobalTheory.T.term_datum_orbit_unique (Z.M p) (Z.agree p).1 (locH Z p) D.R.rS D.R.k (FP p) (finrank_Vp_eq p) (hRel p) d (y p) _ h
        (GlobalTheory.LocOver.Check.over_of_isTermOver _ _ _ (hy p))
    · intro h
      refine ⟨1, fun _ _ => rfl, y p, h, ?_⟩
      rw [GlobalTheory.LocOver.Check.move_one]
      exact hy p
end GlobalTheory.Unfold.TermLocal
