-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU.decompU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:44:25.520541+00:00
-- url     : https://prove2.me/submissions/c5b91f66-6028-45a0-8247-34def6b2f902

import Definitions.hex_f7.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_HOmPOmPU
import Definitions.hex_0e.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_MemSpanOfSharpU
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e5.hex_85.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_frame
import Theorems.hex_bc.hex_db.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_omP_f
import Theorems.hex_05.hex_75.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_z_omP
import Theorems.hex_af.hex_b1.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_mem_perpX_iff
import Theorems.hex_30.hex_dd.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_omP_mem_span
import Theorems.hex_36.hex_90.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_eta_unit
import Theorems.hex_81.hex_28.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_mem_X_ofU
import Theorems.hex_ae.hex_b1.Thm_Formalism_L2_SG_LsDatumA_h_sub_left
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU
theorem _root_.solution (f f' : Fin (r + 1) → V) (T T' : F) (hF : Formalism.MainNotions.ThinScalesBound.FrameK H f T)
    (hF' : Formalism.MainNotions.ThinScalesBound.FrameK H f' T') (hD : IsUnit (H.Dl f f' (r + 1))) (hG : IsUnit (H.Gdet f f' T T'))
    (u : V) (hu : u ∈ Submodule.span E (Set.range (Sum.elim f f'))) (hX : u ∈ H.perp (H.X f)) :
    u - (alU H f f' T u • f (Fin.last r) + (H.h u (f (Fin.last r)) + algebraMap F E T * alU H f f' T u) •
      omP H f f') ∈ H.X f := by
  have hX' := (mem_perpX_iff H f u).1 hX
  apply mem_X_ofU H f f' T T' hF hF' hD hG
  · refine Submodule.sub_mem _ hu (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ (omP_mem_span H f f')))
    exact Submodule.subset_span ⟨Sum.inl _, rfl⟩
  · intro a
    rw [h_sub_left H, H.h_add_left, H.h_smul_left, H.h_smul_left, h_frame H f T hF,
      h_omP_f H f f' hD]
    by_cases ha : a = Fin.last r
    · subst ha
      simp only [and_self, if_true]
      ring
    · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 ha
      simp [ha, hX' a']
  · have hη : (1 + algebraMap F E T * nuU H f f') * Ring.inverse (1 + algebraMap F E T * nuU H f f') = 1 :=
      Ring.mul_inverse_cancel _ (eta_unit H f f' T T' hF' hD hG)
    have e1 : H.h (u - (alU H f f' T u • f (Fin.last r) + (H.h u (f (Fin.last r)) +
        algebraMap F E T * alU H f f' T u) • omP H f f')) (omP H f f') = 0 := by
      rw [h_sub_left H, H.h_add_left, H.h_smul_left, H.h_smul_left, h_z_omP H f f' hD]
      rw [show H.h (omP H f f') (omP H f f') = nuU H f f' from rfl, alU]
      linear_combination (-(H.h u (omP H f f') - nuU H f f' * H.h u (f (Fin.last r)))) * hη
    have e2 : H.h (u - (alU H f f' T u • f (Fin.last r) + (H.h u (f (Fin.last r)) +
        algebraMap F E T * alU H f f' T u) • omP H f f')) (H.om' f f') = 0 := by
      rw [omP, h_smul_right] at e1
      have hu' : IsUnit (M.L.cj (Ring.inverse (H.Dl f f' (r + 1)))) :=
        (IsUnit.map M.L.cj (⟨⟨Ring.inverse (H.Dl f f' (r + 1)), H.Dl f f' (r + 1), Ring.inverse_mul_cancel _ hD,
          Ring.mul_inverse_cancel _ hD⟩, rfl⟩ :
          IsUnit (Ring.inverse (H.Dl f f' (r + 1)))))
      exact hu'.mul_right_eq_zero.1 e1
    rw [H.h_herm, e2, map_zero]
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU
