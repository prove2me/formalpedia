-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.frame_determinant_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:40:11.194723+00:00
-- url     : https://prove2.me/submissions/b5d8e529-e3c7-42fd-a505-8f25bd334103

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
import Theorems.hex_db.hex_c6.Thm_Formalism_MainNotions_KappaEndpoints_lattice_index_le_of_map
import Theorems.hex_81.hex_ba.Thm_Formalism_MainNotions_KappaEndpoints_I_le_Q
import Theorems.hex_49.hex_67.Thm_Formalism_MainNotions_KappaEndpoints_side_index_identity
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_41.hex_8d.Thm_Formalism_MainNotions_BridgeLemma_geo_Xa_le_X
import Theorems.hex_c3.hex_85.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_mem_orth
import Theorems.hex_88.hex_df.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_X_X
import Theorems.hex_5f.hex_0f.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_of_span
import Theorems.hex_8d.hex_b0.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_detIndexG
import Theorems.hex_82.hex_29.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_dual_facts
import Theorems.hex_15.hex_ff.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fg_le
import Theorems.hex_67.hex_d6.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fg_of_le
import Theorems.hex_1e.hex_cc.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_genIdx_via
import Theorems.hex_cc.hex_17.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_hT_swap_int
import Theorems.hex_de.hex_61.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_idx_mul
import Theorems.hex_7a.hex_99.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_idx_pos
import Theorems.hex_19.hex_44.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_mem_dualIn
import Theorems.hex_a2.hex_23.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_starInt
import Theorems.hex_46.hex_33.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_idx_sup
import Theorems.hex_3c.hex_88.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_span_le
import Theorems.hex_4b.hex_12.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_symm_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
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
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) (hu : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (F : LFlag S r T) (F' : LFlag S r T') (j : ℕ)
    (hX : Xsp F ≤ Xflag F j ⊔ Isp F.fl F'.fl) (hX' : Xsp F' ≤ Xflag F' j ⊔ Isp F.fl F'.fl)
    (hd : Xflag F j ⊓ Isp F.fl F'.fl = ⊥) (hd' : Xflag F' j ⊓ Isp F.fl F'.fl = ⊥)
    (hQX : t3Q F F' ⊓ Xsp F ≤ Isp F.fl F'.fl) (hQX' : t3Q F F' ⊓ Xsp F' ≤ Isp F.fl F'.fl) :
    (((idx S (t3L Λ F F') (lamOneLattice Λ F F') * idx S (t3BN Λ F F') (t3BD Λ F F')) *
      (idx S (XLam Λ F) ((Λ ⊓ toO S (Xflag F j)) ⊔ (Λ ⊓ toO S (Isp F.fl F'.fl))) *
        idx S (XLam Λ F') ((Λ ⊓ toO S (Xflag F' j)) ⊔ (Λ ⊓ toO S (Isp F.fl F'.fl)))) : ℕ) : ℝ) ≤
      latDet S ((Λ ⊓ toO S (Xflag F j)) ⊔ (Λ ⊓ toO S (Xflag F' j))) := by
  have hXjX : Xflag F j ≤ Xsp F := geo_Xa_le_X F.fl j
  have hXjX' : Xflag F' j ≤ Xsp F' := geo_Xa_le_X F'.fl j
  have hIQ := I_le_Q F F'
  set PX : Submodule (𝓞 E) S.V := (Lrep Λ F ⊔ toO S (t3Q F F')) ⊓ toO S (Xsp F) with hPXd
  set BX : Submodule (𝓞 E) S.V := (Λ ⊔ toO S (Xsp F)) ⊓ toO S (Xsp F') with hBXd
  have hI_PX : toO S (Isp F.fl F'.fl) ≤ PX := fun x hx => ⟨Submodule.mem_sup_right (hIQ hx), hx.1⟩
  have hI_BX : toO S (Isp F.fl F'.fl) ≤ BX := fun x hx => ⟨Submodule.mem_sup_right hx.1, hx.2⟩
  have hA_PX : Λ ⊓ toO S (Xsp F) ≤ PX := fun x hx =>
    ⟨Submodule.mem_sup_left ⟨hx.1, (a_mem_orth _ _).2 (fun w hw => b_X_X F hw hx.2)⟩, hx.2⟩
  have hA_BX : Λ ⊓ toO S (Xsp F') ≤ BX := fun x hx => ⟨Submodule.mem_sup_left hx.1, hx.2⟩
  have int : ∀ x ∈ PX, ∀ y ∈ BX, ∃ o : 𝓞 E, (o : E) = S.hT x y := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
    obtain ⟨l, hl, q, hq, rfl⟩ := Submodule.mem_sup.1 hx1
    obtain ⟨m, hm, x0, hx0, rfl⟩ := Submodule.mem_sup.1 hy1
    have hq' := (a_mem_orth _ _).1 (show q ∈ orth S (Xsp F ⊔ Xsp F') from hq)
    have hx0' : x0 ∈ Xsp F := hx0
    have hx2' : l + q ∈ Xsp F := hx2
    have hy2' : m + x0 ∈ Xsp F' := hy2
    have h1 : S.hT (l + q) x0 = 0 := b_X_X F hx2' hx0'
    have h2 : S.hT q (m + x0) = 0 := p_symm_zero S (hq' _ (Submodule.mem_sup_right hy2'))
    have h3 : S.hT q x0 = 0 := p_symm_zero S (hq' _ (Submodule.mem_sup_left hx0'))
    have h4 : S.hT q m = 0 := by rw [map_add, h3, add_zero] at h2; exact h2
    have e : S.hT (l + q) (m + x0) = S.hT l m := by
      rw [map_add, h1, add_zero, LinearMap.map_add₂, h4, add_zero]
    rw [e]
    obtain ⟨o, ho⟩ := Submodule.mem_one.1 (i_int Λ hu hl.1 hm)
    exact ⟨o, ho⟩
  have hdisj : Xflag F j ⊓ Xflag F' j = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    have h3 : x ∈ Xflag F j ⊓ Isp F.fl F'.fl := ⟨h1, hXjX h1, hXjX' h2⟩
    rw [hd] at h3; exact h3
  have nd : (Xflag F j ⊔ Xflag F' j) ⊓ orth S (Xflag F j ⊔ Xflag F' j) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    have h2' := (a_mem_orth _ _).1 h2
    obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 h1
    have haQ : a ∈ t3Q F F' := by
      rw [t3Q, a_mem_orth]
      intro w hw
      obtain ⟨v, hv, v', hv', rfl⟩ := Submodule.mem_sup.1 hw
      obtain ⟨y, hy, i, hi, rfl⟩ := Submodule.mem_sup.1 (hX' hv')
      have k1 : S.hT v a = 0 := b_X_X F hv (hXjX ha)
      have k2 : S.hT i a = 0 := b_X_X F hi.1 (hXjX ha)
      have k3 : S.hT y a = 0 := by
        have k4 := h2' y (Submodule.mem_sup_right hy)
        rw [map_add, b_X_X F' (hXjX' hy) (hXjX' ha'), add_zero] at k4
        exact k4
      rw [LinearMap.map_add₂, LinearMap.map_add₂, k1, k2, k3]; simp
    have haQ' : a' ∈ t3Q F F' := by
      rw [t3Q, a_mem_orth]
      intro w hw
      obtain ⟨v, hv, v', hv', rfl⟩ := Submodule.mem_sup.1 hw
      obtain ⟨y, hy, i, hi, rfl⟩ := Submodule.mem_sup.1 (hX hv)
      have k1 : S.hT v' a' = 0 := b_X_X F' hv' (hXjX' ha')
      have k2 : S.hT i a' = 0 := b_X_X F' hi.2 (hXjX' ha')
      have k3 : S.hT y a' = 0 := by
        have k4 := h2' y (Submodule.mem_sup_left hy)
        rw [map_add, b_X_X F (hXjX hy) (hXjX ha), zero_add] at k4
        exact k4
      rw [LinearMap.map_add₂, LinearMap.map_add₂, k1, k2, k3]; simp
    have ha0 : a ∈ Xflag F j ⊓ Isp F.fl F'.fl := ⟨ha, hQX ⟨haQ, hXjX ha⟩⟩
    have ha0' : a' ∈ Xflag F' j ⊓ Isp F.fl F'.fl := ⟨ha', hQX' ⟨haQ', hXjX' ha'⟩⟩
    rw [hd] at ha0
    rw [hd'] at ha0'
    rw [(Submodule.mem_bot E).1 ha0, (Submodule.mem_bot E).1 ha0', add_zero]
    exact Submodule.zero_mem _
  set N0 : Submodule (𝓞 E) S.V := (Λ ⊓ toO S (Xflag F j)) ⊔ (Λ ⊓ toO S (Xflag F' j)) with hN0
  set M : Submodule (𝓞 E) S.V := (PX ⊓ toO S (Xflag F j)) ⊔ (BX ⊓ toO S (Xflag F' j)) with hM
  have hF1 : Λ ⊓ toO S (Xflag F j) ≤ PX ⊓ toO S (Xflag F j) := fun x hx => ⟨hA_PX ⟨hx.1, hXjX hx.2⟩, hx.2⟩
  have hF2 : Λ ⊓ toO S (Xflag F' j) ≤ BX ⊓ toO S (Xflag F' j) := fun x hx => ⟨hA_BX ⟨hx.1, hXjX' hx.2⟩, hx.2⟩
  have hN0M : N0 ≤ M := sup_le_sup hF1 hF2
  have sN0 : spanE S N0 = Xflag F j ⊔ Xflag F' j := by
    unfold spanE
    rw [hN0, a_span_sup, a_span_inf Λ hΛ, a_span_inf Λ hΛ]
  have hMU : M ≤ toO S (Xflag F j ⊔ Xflag F' j) :=
    sup_le (fun x hx => Submodule.mem_sup_left hx.2) (fun x hx => Submodule.mem_sup_right hx.2)
  have sM : spanE S M = Xflag F j ⊔ Xflag F' j :=
    le_antisymm (h_span_le hMU) (sN0 ▸ Submodule.span_mono hN0M)
  have intM : ∀ x ∈ M, ∀ y ∈ M, ∃ o : 𝓞 E, (o : E) = S.hT x y := by
    intro x hx y hy
    obtain ⟨p, hp, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨p', hp', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨o1, ho1⟩ := int p hp.1 b' hb'.1
    obtain ⟨o2, ho2⟩ := g_hT_swap_int g_starInt (int p' hp'.1 b hb.1)
    refine ⟨o1 + o2, ?_⟩
    have z1 : S.hT p p' = 0 := b_X_X F hp.1.2 hp'.1.2
    have z2 : S.hT b b' = 0 := b_X_X F' hb.1.2 hb'.1.2
    rw [LinearMap.map_add₂, map_add, map_add, z1, z2, ← ho1, ← ho2]
    push_cast
    ring
  have fN0 : N0.FG := (g_fg_of_le Λ hΛ inf_le_left).sup (g_fg_of_le Λ hΛ inf_le_left)
  obtain ⟨fdN, -, -⟩ := g_dual_facts g_starInt nd fN0 sN0
  have hMdN : M ≤ dualIn S N0 := fun x hx =>
    g_mem_dualIn.2 ⟨fun y hy => intM y (hN0M hy) x hx, by rw [sN0]; exact hMU hx⟩
  have fM : M.FG := g_fg_le fdN hMdN
  have logDerivLAtOne : latDet S N0 = latDet S M * (g_idx M N0 : ℝ) :=
    g_detIndexG g_starInt M N0 hN0M fM (sM.trans sN0.symm) (by rw [sM]; exact nd)
  obtain ⟨fdM, sdM, -⟩ := g_dual_facts g_starInt nd fM sM
  have hMM : M ≤ dualIn S M := fun x hx =>
    g_mem_dualIn.2 ⟨fun y hy => intM y hy x hx, by rw [sM]; exact hMU hx⟩
  have hdet1 : 1 ≤ latDet S M := by
    have g := g_genIdx_via fdM fM hMM le_rfl (g_Comm_of_span fdM (by rw [sdM, sM])) (g_Comm_of_span fM le_rfl)
    have p1 : 0 < g_idx M M := g_idx_pos fM (g_Comm_of_span fM le_rfl)
    have p2 : 0 < g_idx (dualIn S M) M := g_idx_pos fdM (g_Comm_of_span fdM (by rw [sdM, sM]))
    have h1 : g_idx M M = 1 := by
      have h2 := g_idx_mul (le_refl M) (le_refl M)
      exact Nat.eq_of_mul_eq_mul_left p1 (by rw [h2, mul_one])
    show 1 ≤ Real.sqrt (genIdx S (dualIn S M) M)
    rw [g, h1, Nat.cast_one, div_one, Real.one_le_sqrt]
    exact_mod_cast p2
  have hsup : g_idx M N0 = g_idx (PX ⊓ toO S (Xflag F j)) (Λ ⊓ toO S (Xflag F j)) *
      g_idx (BX ⊓ toO S (Xflag F' j)) (Λ ⊓ toO S (Xflag F' j)) :=
    h_idx_sup hdisj inf_le_right hF1 inf_le_right hF2
  have side1 := side_index_identity Λ (Xsp F) (Xflag F j) (Isp F.fl F'.fl) hXjX inf_le_left hX hd PX hI_PX inf_le_right hA_PX
  have side2 := side_index_identity Λ (Xsp F') (Xflag F' j) (Isp F.fl F'.fl) hXjX' inf_le_right hX' hd' BX hI_BX inf_le_right hA_BX
  have pos : 0 < g_idx M N0 := g_idx_pos fM (g_Comm_of_span fM (by rw [sM, sN0]))
  rw [hsup, ← side1, ← side2] at pos
  have nz1 : g_idx PX ((Λ ⊓ toO S (Xsp F)) ⊔ toO S (Isp F.fl F'.fl)) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul pos.ne')
  have nz2 : g_idx BX ((Λ ⊓ toO S (Xsp F')) ⊔ toO S (Isp F.fl F'.fl)) ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul pos.ne')
  have le1 : idx S (t3L Λ F F') (lamOneLattice Λ F F') ≤ g_idx PX ((Λ ⊓ toO S (Xsp F)) ⊔ toO S (Isp F.fl F'.fl)) := by
    refine lattice_index_le_of_map (fun y x => x ∈ Xsp F ∧ y + x ∈ Λ) nz1 ?_ ?_
    · rintro y ⟨⟨h1, -⟩, hyQ⟩
      obtain ⟨l, hl, x0, hx0, rfl⟩ := Submodule.mem_sup.1 h1
      have hx0' : x0 ∈ Xsp F := hx0
      refine ⟨-x0, ⟨?_, Submodule.neg_mem _ hx0'⟩, Submodule.neg_mem _ hx0', by simpa using hl.1⟩
      have e : -x0 = l + -(l + x0) := by abel
      rw [e]
      exact Submodule.add_mem_sup hl (Submodule.neg_mem _ hyQ)
    · rintro y₁ hy₁ y₂ hy₂ x₁ x₂ ⟨-, k₁⟩ ⟨-, k₂⟩ hx
      obtain ⟨a, ha, i, hi, e⟩ := Submodule.mem_sup.1 hx
      have hi' : i ∈ Isp F.fl F'.fl := hi
      have hμ : (y₁ - y₂) + i ∈ Λ := by
        have e2 : (y₁ - y₂) + i = (y₁ + x₁) - (y₂ + x₂) - a := by
          have e3 : i = (x₁ - x₂) - a := by rw [← e]; abel
          rw [e3]; abel
        rw [e2]
        exact Λ.sub_mem (Λ.sub_mem k₁ k₂) ha.1
      have hμQ : (y₁ - y₂) + i ∈ t3Q F F' :=
        Submodule.add_mem _ (Submodule.sub_mem _ hy₁.2 hy₂.2) (hIQ hi')
      have e4 : y₁ - y₂ = ((y₁ - y₂) + i) + -i := by abel
      rw [e4]
      exact Submodule.add_mem_sup ⟨hμ, hμQ⟩ (Submodule.neg_mem _ hi)
  have le2 : idx S (t3BN Λ F F') (t3BD Λ F F') ≤ g_idx BX ((Λ ⊓ toO S (Xsp F')) ⊔ toO S (Isp F.fl F'.fl)) := by
    refine lattice_index_le_of_map (fun b x' => x' ∈ Xsp F' ∧ b + x' ∈ Xsp F) nz2 ?_ ?_
    · rintro b ⟨hb1, hb2⟩
      obtain ⟨x, hx, x'', hx'', rfl⟩ := Submodule.mem_sup.1 hb2
      refine ⟨-x'', ⟨?_, Submodule.neg_mem _ hx''⟩, Submodule.neg_mem _ hx'', by simpa using hx⟩
      have e : -x'' = -(x + x'') + x := by abel
      rw [e]
      exact Submodule.add_mem_sup (Λ.neg_mem hb1) hx
    · rintro b₁ hb₁ b₂ hb₂ x₁ x₂ ⟨-, k₁⟩ ⟨-, k₂⟩ hx
      obtain ⟨a', ha', i, hi, e⟩ := Submodule.mem_sup.1 hx
      have hi' : i ∈ Isp F.fl F'.fl := hi
      have hA : (b₁ - b₂) + a' ∈ XLam Λ F := by
        refine ⟨Λ.add_mem (Λ.sub_mem hb₁.1 hb₂.1) ha'.1, ?_⟩
        have e2 : (b₁ - b₂) + a' = (b₁ + x₁) - (b₂ + x₂) - i := by
          have e3 : a' = (x₁ - x₂) - i := by rw [← e]; abel
          rw [e3]; abel
        show (b₁ - b₂) + a' ∈ Xsp F
        rw [e2]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ k₁ k₂) hi'.1
      have e4 : b₁ - b₂ = ((b₁ - b₂) + a') + -a' := by abel
      rw [e4]
      exact Submodule.add_mem_sup hA (Submodule.neg_mem _ ha')
  have hnat : (idx S (t3L Λ F F') (lamOneLattice Λ F F') * idx S (t3BN Λ F F') (t3BD Λ F F')) *
      (idx S (XLam Λ F) ((Λ ⊓ toO S (Xflag F j)) ⊔ (Λ ⊓ toO S (Isp F.fl F'.fl))) *
        idx S (XLam Λ F') ((Λ ⊓ toO S (Xflag F' j)) ⊔ (Λ ⊓ toO S (Isp F.fl F'.fl)))) ≤ g_idx M N0 := by
    rw [hsup, ← side1, ← side2]
    calc _ ≤ (g_idx PX ((Λ ⊓ toO S (Xsp F)) ⊔ toO S (Isp F.fl F'.fl)) *
          g_idx BX ((Λ ⊓ toO S (Xsp F')) ⊔ toO S (Isp F.fl F'.fl))) *
        (idx S (XLam Λ F) ((Λ ⊓ toO S (Xflag F j)) ⊔ (Λ ⊓ toO S (Isp F.fl F'.fl))) *
          idx S (XLam Λ F') ((Λ ⊓ toO S (Xflag F' j)) ⊔ (Λ ⊓ toO S (Isp F.fl F'.fl)))) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul le1 le2)
      _ = _ := by
          show _ = g_idx (XLam Λ F) _ * _ * (g_idx (XLam Λ F') _ * _)
          unfold idx g_idx
          ring
  rw [logDerivLAtOne]
  calc _ ≤ (g_idx M N0 : ℝ) := by exact_mod_cast hnat
    _ ≤ latDet S M * (g_idx M N0 : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hdet1
end Formalism.MainNotions.KappaEndpoints
