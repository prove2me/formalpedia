-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.NGMat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:21:04.046605+00:00
-- url     : https://prove2.me/submissions/5438f9fe-d227-471b-96ef-950e73f6ce6e

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_27.hex_77.Thm_Formalism_MainNotions_KappaEndpoints_ng_isUnitO_of_mul
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_KappaEndpoints_NgmLow_mul
import Theorems.hex_a3.hex_fd.Thm_Formalism_MainNotions_KappaEndpoints_NgmUp_mul
import Theorems.hex_d8.hex_29.Thm_Formalism_MainNotions_KappaEndpoints_NgmInt_mul
import Theorems.hex_46.hex_75.Thm_Formalism_MainNotions_KappaEndpoints_NgmLP_mul
import Theorems.hex_2a.hex_72.Thm_Formalism_MainNotions_KappaEndpoints_NgmUP_mul__2a7299
import Theorems.hex_fd.hex_d2.Thm_Formalism_MainNotions_KappaEndpoints_ngm_main
import Theorems.hex_5b.hex_a2.Thm_Formalism_MainNotions_KappaEndpoints_ngm_sig_lt
import Theorems.hex_f5.hex_cb.Thm_Formalism_MainNotions_KappaEndpoints_ngm_sig_inj
import Theorems.hex_6b.hex_2c.Thm_Formalism_MainNotions_KappaEndpoints_ngm_entryL
import Theorems.hex_b8.hex_d8.Thm_Formalism_MainNotions_KappaEndpoints_ngm_pt_inv
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b6.hex_f8.Thm_Formalism_MainNotions_BridgeLemma_isUnitO_neg_one_pow
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (hP : P.PrimeTo) (hR : P.RelG (theta M)) : NGMat P := by
  obtain ⟨w, hw⟩ := hR.2.2.2.2.2.1
  have hsq : ∀ k : ℕ, ((-1 : E) ^ k) * ((-1 : E) ^ k) = 1 := fun k => by rw [← mul_pow]; simp
  have hZ : ∀ a b : Fin (r + 1), H.Zhat P.A.f P.B.f a b = (-1) ^ (r - b.val) * ptEntryL w.blocks a b := by
    intro a b
    have := hw a b
    unfold Pt.mat at this
    rw [← this, ← mul_assoc, hsq, one_mul]
  have hD : ∀ l, l ≤ r + 1 → P.Dm l = (∏ j : Fin l, (-1 : E) ^ (r - j.val)) * ngLm (ptEntryL w.blocks) l := by
    intro l hl
    unfold FPair.Dm HermSp.Dl ngLm
    rw [dif_pos hl, ← Matrix.det_mul_row]
    congr 1
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    rw [hZ]
    rfl
  have hε : ∀ l, IsUnitO M (∏ j : Fin l, (-1 : E) ^ (r - j.val)) := by
    intro l
    refine ⟨M.L.O.prod_mem (fun j _ => (isUnitO_neg_one_pow (M := M) _).1), ∏ j : Fin l, (-1 : E) ^ (r - j.val),
      M.L.O.prod_mem (fun j _ => (isUnitO_neg_one_pow (M := M) _).1), ?_⟩
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun j _ => hsq _)
  have hinv := ngm_pt_inv (M := M) w.blocks (fun l hl hle hu => by
    rw [w.size] at hle
    refine ng_isUnitO_of_mul ?_ (hε l)
    rw [← hD l hle]
    refine hP.2.2 l ?_
    unfold FPair.ends
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨Finset.mem_range.2 (by omega), hl, ?_⟩
    rw [hD l hle]
    obtain ⟨_, y, _, hy⟩ := hε l
    exact (IsUnit.of_mul_eq_one _ hy).mul hu)
  have hlt : ∀ a : Fin (r + 1), a.val < (w.blocks.map (fun b => (b.2 : ℕ))).sum := fun a => by rw [w.size]; exact a.2
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin (r + 1) → Fin (r + 1), ∀ a, (σ a).val = ngmSig w.blocks a.val :=
    ⟨fun a => ⟨ngmSig w.blocks a.val, by have := ngm_sig_lt w.blocks a.val (hlt a); rwa [w.size] at this⟩, fun _ => rfl⟩
  have hσi : Function.Injective σ := fun a a' he =>
    Fin.ext (ngm_sig_inj w.blocks a.val a'.val (hlt a) (hlt a') (by rw [← hσ, ← hσ, he]))
  have hmono : H.Zhat P.A.f P.B.f =
      ngmMono σ (fun a => (-1) ^ (r - (σ a).val) * ((ngmT w.blocks a.val : Eˣ) : E)) := by
    ext a b
    rw [hZ, ngm_entryL w.blocks a.val b.val (hlt a)]
    unfold ngmMono
    by_cases hb : b = σ a
    · rw [if_pos hb, if_pos (by rw [hb, hσ]), hb]
    · rw [if_neg hb, if_neg (fun he => hb (Fin.ext (he.trans (hσ a).symm))), mul_zero]
  intro Lo Up hLo hUp hint
  rw [hmono] at hint ⊢
  obtain ⟨A, B, A', B', hL, hU, he⟩ := ngm_main M.L.O hσi
    (ti := fun a => (-1) ^ (r - (σ a).val) * (((ngmT w.blocks a.val)⁻¹ : Eˣ) : E))
    (fun a => M.L.O.mul_mem (isUnitO_neg_one_pow (M := M) _).1 (hinv _))
    (fun a => by
      have e : (-1 : E) ^ (r - (σ a).val) * (((ngmT w.blocks a.val)⁻¹ : Eˣ) : E) *
          ((-1) ^ (r - (σ a).val) * ((ngmT w.blocks a.val : Eˣ) : E)) =
          ((-1 : E) ^ (r - (σ a).val) * (-1) ^ (r - (σ a).val)) *
            ((((ngmT w.blocks a.val)⁻¹ : Eˣ) : E) * ((ngmT w.blocks a.val : Eˣ) : E)) := by ring
      rw [e, hsq, Units.inv_mul, one_mul])
    Lo Up ⟨hLo.2, hLo.1⟩ ⟨hUp.2, hUp.1⟩ hint
  exact ⟨A, A', ⟨hL.1.2, hL.1.1⟩, ⟨hU.1.2, hU.1.1⟩, hL.2.1, hU.2.1, he⟩
end Formalism.MainNotions.KappaEndpoints
