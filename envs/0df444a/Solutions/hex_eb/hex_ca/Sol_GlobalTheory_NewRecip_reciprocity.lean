-- Prove2me | solution 1 for GlobalTheory.NewRecip.reciprocity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:13:58.985494+00:00
-- url     : https://prove2.me/submissions/c8aab815-f019-4339-9471-5ae3c61b4819

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_f8.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleUnramifiedOutsideVanishOnKernel
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedRepresentationKillsSmallSubgroupStatement
import Definitions.hex_92.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairingEquivariantStatement
import Definitions.hex_71.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumInvEqZeroOfUnramifiedCocyclePowStatement
import Definitions.hex_73.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameCupProductInvariantUnramifiedHomStatement
import Definitions.hex_24.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityRelaxedSelmerDualSelmerNewPlace
import Theorems.hex_db.hex_45.Thm_GlobalTheory_NewRecip_ine_le_of_normal
import Theorems.hex_fb.hex_26.Thm_GlobalTheory_NewRecip_NS_le
import Theorems.hex_0a.hex_6b.Thm_GlobalTheory_NewRecip_loc_eq_zero
import Theorems.hex_72.hex_8b.Thm_GlobalTheory_NewRecip_spl_subset
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_NewRecip_sq_eq_zero
import Theorems.hex_31.hex_28.Thm_GlobalTheory_NewRecip_local_pair
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ca.hex_d6.Thm_GlobalTheory_T_pairing_equivariant_alt
import Theorems.hex_d6.hex_dd.Thm_GlobalTheory_T_sum_local_inv_eq_zero_of_unramified_cocycle_pow
import Theorems.hex_a8.hex_01.Thm_GlobalTheory_T_twisted_representation_kills_small_subgroup
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_TameQuot_IsUnifRoot_ne_zero
import Theorems.hex_9b.hex_2b.Thm_GlobalTheory_TwistDet_antiHom_cConj
import Theorems.hex_c6.hex_9e.Thm_GlobalTheory_TwistDet_cConj_apply
import Theorems.hex_70.hex_64.Thm_GlobalTheory_TwistDet_cConj_cConj
import Theorems.hex_c0.hex_75.Thm_GlobalTheory_TwistDet_cConj_mem_ine
import Theorems.hex_cc.hex_30.Thm_GlobalTheory_TwistDet_exists_isConjPl
import Theorems.hex_07.hex_5f.Thm_GlobalTheory_TwistDet_isConjPl_symm
import Theorems.hex_56.hex_38.Thm_GlobalTheory_TwistDet_isConjPl_unique
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_TwistDet_isPlaceOver_moveVal_cc
import Theorems.hex_e0.hex_94.Thm_GlobalTheory_TwistDet_ne_of_isSplitPl
import Theorems.hex_6b.hex_3a.Thm_GlobalTheory_TwistDet_over_refl
import Theorems.hex_40.hex_db.Thm_GlobalTheory_UnramCocycle_kerSub_isClosed
import Theorems.hex_9c.hex_69.Thm_GlobalTheory_UnramCocycle_kerSub_normal
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec
import Theorems.hex_7a.hex_cd.Thm_ReciprocityTheory_Gal_mem_Sel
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate GlobalTheory.AntiRamConj GlobalTheory.UnramCocycle
open GlobalTheory GlobalTheory.NewRecip
set_option maxHeartbeats 800000
namespace GlobalTheory.NewRecip
theorem _root_.solution : PoitouTateTotallyComplex → TameLocal → ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X) (i : X.Tw) (s : X.Sig i), 0 < nu X i → ∀ (M : ℕ) (L : Subgroup (GE N)) (z : GE N) (p : PlE D.host) (d : GE N →* Multiplicative (ZMod (X.l i ^ M))) (σ γ : GE N), nu X i + 2 ≤ M → Small2 i s M L z → NewPl i M L p d σ γ → ∀ (A : Type) [CommRing A] [IsLocalRing A] [Finite A] [Algebra (X.O0 i) A] (κ : GE N →* Aˣ) (Q Q' : Finset (PlE D.host)) (ρ : GE N →* GL (Fin D.R.r) (X.O0 i)), Setup bkP i s κ Q → Kills i A → IsDual i s ρ → AntiHom X.cc κ → (∀ g ∈ DecV N p, κ g = 1) → (∀ v, v ∈ Q' ↔ v ∈ Q ∨ Over p v) → ∀ (Y : Type) [AddCommGroup Y] [Module A Y] [TopologicalSpace Y] [DiscreteTopology Y] (Y' : Type) [AddCommGroup Y'] [Module A Y'] [TopologicalSpace Y'] [DiscreteTopology Y'] (β : Y →+ Y' →+ ZMod (X.l i ^ (nu X i + 1))), Bal A β → ∀ (y : Z1 (repOn ρ κ⁻¹ Y')) (f : GE N → Fin D.R.r → Y), DualSel bkP i s κ ρ β Q y → SelC bkP i s κ Y Q' f → vecPair D.R.r β (f γ) (y.1 σ) = vecPair D.R.r β (f (cConj X γ)) (y.1 (cConj X σ)) := by
  intro hPT hT D N X bkP i s hl2 M L z p d σ γ hM hS hp A _ _ _ _ κ Q Q' ρ hset hK hρ hanti hκ hQ' Y _ _ _ _ Y' _ _ _ _ β hβ
    y f hy hf
  classical
  obtain ⟨x, rfl, hx⟩ := hf
  obtain ⟨hp0, hsplit, hnorm, hDL, hd, hσ, hγ, hdγ⟩ := hp
  have hl : (X.l i).Prime := Fact.out
  haveI : NeZero (X.l i ^ (nu X i + 1)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  haveI : IsCMField D.host.E := D.host.isCMField_hostE
  haveI : IsAlgClosed N.Om := IsAlgClosure.isAlgClosed D.host.E
  haveI : CharZero N.Om := charZero_of_injective_algebraMap (algebraMap D.host.E N.Om).injective
  haveI : NeZero ((X.l i : ℕ) : N.Om) := ⟨Nat.cast_ne_zero.mpr hl.ne_zero⟩
  haveI : NeZero ((X.l i ^ (nu X i + 1) : ℕ) : N.Om) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ hl.ne_zero)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot N.Om (X.l i ^ (nu X i + 1))
  obtain ⟨inv, hinv, hsum⟩ := GlobalTheory.T.sum_local_inv_eq_zero_of_unramified_cocycle_pow hPT D.host.E N.Om (X.l i) (nu X i + 1) ζ (show 0 < nu X i + 1 by omega) hζ
  obtain ⟨hc, hc', hB, hunr⟩ := GlobalTheory.T.pairing_equivariant_alt D N X bkP i s A κ Q ρ hset hK hρ Y Y' β hβ
  have hS0 : ∀ v, Over p v → v ∉ placesOver D.host.E (X.l i) ∧ v ∉ Spl (X := X) i := fun v hv =>
    ⟨fun e => hp0 v hv (X.twistExcludedPlaces_contains_residueChar i e), fun e => hp0 v hv (spl_subset e)⟩
  have hq : normV p ≡ 1 [MOD X.l i ^ (nu X i + 1)] := by
    have h1 : normV p ≡ 1 [MOD 2 * X.l i ^ M] := by
      rw [← hnorm]
      exact (Nat.mod_modEq _ _).symm
    exact h1.of_dvd (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) 2)
  let H : Subgroup (GE N) := L ⊓ κ.ker
  have hHn : H.Normal := haveI := hS.1.2.1; inferInstance
  have hHc : ∀ g ∈ H, cConj X g ∈ H := fun g hg =>
    ⟨(hS.1.2.2.1 g _ (cConj_apply X g)).1 hg.1, by
      change κ (cConj X g) = 1
      rw [antiHom_cConj X hanti, show κ g = 1 from hg.2, inv_one]⟩
  have hHt : ∀ g ∈ H, (∀ m, repOn (Tgl i s) κ Y g m = m) ∧ (∀ m, repOn ρ κ⁻¹ Y' g m = m) ∧
      cycMod D.host.E N.Om (X.l i) (nu X i + 1) g = 1 := fun g hg => by
    have h1 := GlobalTheory.T.twisted_representation_kills_small_subgroup D N X i s hl2 M L z (by omega) hS A κ ρ hK hρ Y g hg.1
    have h2 := GlobalTheory.T.twisted_representation_kills_small_subgroup D N X i s hl2 M L z (by omega) hS A κ⁻¹ ρ hK hρ Y' g hg.1
    have h3 : κ g = 1 := hg.2
    refine ⟨fun m => ?_, fun m => ?_, h1.2.2⟩
    · rw [h1.1, h3, Units.val_one, one_smul]
    · rw [h2.2.1, MonoidHom.inv_apply, h3, inv_one, Units.val_one, one_smul]
  have hDH : ∀ g ∈ DecV N p, g ∈ H := fun g hg => ⟨hDL hg, hκ g hg⟩
  obtain ⟨pb, hpb⟩ := exists_isConjPl p
  have hne : p ≠ pb := ne_of_isSplitPl hsplit hpb
  have hover : ∀ v, Over p v ↔ v = p ∨ v = pb := fun v =>
    or_congr_right ⟨fun e => isConjPl_unique e hpb, fun e => e ▸ hpb⟩
  have hIp : ∀ B, IsPlaceOver B p → Ine (F := D.host.E) B ≤ H := fun B hB =>
    ine_le_of_normal hHn (N.plOm.2 p) hB fun g hg => hDH g (Ine_le_Dec _ hg)
  have hI : ∀ v, Over p v → Ine (F := D.host.E) (N.plOm.1 v) ≤ H := fun v hv g hg => by
    rcases hv with rfl | hv
    · exact hIp _ (N.plOm.2 _) hg
    · have := hHc _ (hIp _ (isPlaceOver_moveVal_cc X (isConjPl_symm hv) (N.plOm.2 v)) (cConj_mem_ine X hg))
      rwa [cConj_cConj] at this
  have hyI : ∀ v, Over p v → ∀ B, IsPlaceOver B v → ∀ τ ∈ Ine (F := D.host.E) B, y.1 τ = 0 := fun v hv B hB τ hτ => by
    refine (ine_le_of_normal (kerSub_normal _ y) (N.plOm.2 v) hB (fun g hg => ?_) hτ).1
    have ht := (hHt g (hI v hv hg)).2.1
    refine ⟨?_, ht⟩
    by_cases e : v ∈ Q
    · obtain ⟨m, hm⟩ := hy.2.1 v (Or.inr e)
      rw [hm g (Ine_le_Dec _ hg), ht, sub_self]
    · exact hy.1 v (hS0 v hv).1 (hS0 v hv).2 e g hg
  obtain ⟨u, hu⟩ := local_pair hT (show 0 < nu X i + 1 by omega) hc' hB
    (fun m => by rw [← Nat.cast_smul_eq_nsmul A, sq_eq_zero hK, zero_smul]) hζ hinv (hS0 _ (over_refl p)).1 hq
    (fun g hg => hHt g (hDH g hg)) (fun g hg => hHt _ (hHc g (hDH g hg))) (by omega) d hd hγ hdγ hσ
  obtain ⟨e1, e2⟩ := hu x y (hyI _ (over_refl _) _ (N.plOm.2 _))
    (hyI _ (Or.inr hpb) _ (isPlaceOver_moveVal_cc X hpb (N.plOm.2 _)))
  let Av : PlE D.host → ValuationSubring N.Om := Function.update N.plOm.1 pb (moveVal X.cc (N.plOm.1 p))
  have hAb : Av pb = moveVal X.cc (N.plOm.1 p) := Function.update_self ..
  have hAv : ∀ v, v ≠ pb → Av v = N.plOm.1 v := fun v hv => Function.update_of_ne hv ..
  have hplace : ∀ v, IsPlaceOver (Av v) v := fun v => by
    by_cases hv : v = pb
    · rw [hv, hAb]
      exact isPlaceOver_moveVal_cc X hpb (N.plOm.2 _)
    · rw [hAv v hv]
      exact N.plOm.2 v
  let S : Finset (PlE D.host) := (X.S0 i).filter (fun v => v ∈ placesOver D.host.E (X.l i) ∨ v ∈ Spl (X := X) i) ∪ Q'
  have hmem : ∀ v, v ∈ S ↔ v ∈ placesOver D.host.E (X.l i) ∨ v ∈ Spl (X := X) i ∨ v ∈ Q' := fun v => by
    rw [Finset.mem_union, Finset.mem_filter, ← or_assoc]
    exact or_congr_left ⟨fun e => e.2, fun e => ⟨e.elim (fun e => X.twistExcludedPlaces_contains_residueChar i e) fun e => spl_subset e, e⟩⟩
  have hout : ∀ v ∉ (S : Set (PlE D.host)), v ∉ placesOver D.host.E (X.l i) ∧ v ∉ Spl (X := X) i ∧ v ∉ Q' := fun v hv => by
    simpa only [Finset.mem_coe, hmem, not_or] using hv
  have houtQ : ∀ v ∉ (S : Set (PlE D.host)), v ∉ Q := fun v hv e => (hout v hv).2.2 ((hQ' v).2 (Or.inl e))
  have hxloc := (mem_Sel _ _ _ _ _).1 hx
  have hxN := NS_le (S := S) (kerSub_normal _ x) (kerSub_isClosed _ hc x) N.plOm fun v hv τ hτ => by
    have ht := (hunr v (hout v hv).1 (hout v hv).2.1 (houtQ v hv) _ (N.plOm.2 v) τ hτ).1
    refine ⟨?_, fun m => by rw [ht, Module.End.one_apply]⟩
    have h := hxloc v
    unfold Formalism.GaloisCohomology.bkCond at h
    rw [if_neg (show ¬ ((X.l i : ℕ) : 𝓞 D.host.E) ∈ v.asIdeal from (hout v hv).1),
      if_neg (fun e => e.elim (hout v hv).2.1 (hout v hv).2.2)] at h
    obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 h)
    have h3 : x.1 τ = repOn (Tgl i s) κ Y τ m - m := hm ⟨⟨τ, Ine_le_Dec _ hτ⟩, hτ⟩
    rw [h3, ht, Module.End.one_apply, sub_self]
  have hyN := NS_le (S := S) (kerSub_normal _ y) (kerSub_isClosed _ hc' y) N.plOm fun v hv τ hτ =>
    ⟨hy.1 v (hout v hv).1 (hout v hv).2.1 (houtQ v hv) τ hτ, fun m => by
      rw [(hunr v (hout v hv).1 (hout v hv).2.1 (houtQ v hv) _ (N.plOm.2 v) τ hτ).2, Module.End.one_apply]⟩
  let t : ValuationSubring N.Om → ZMod (X.l i ^ (nu X i + 1)) := fun B =>
    inv B (Submodule.Quotient.mk (locZ B (cupZ hc' hB x y)))
  have h0 : ∑ v ∈ S, t (Av v) = 0 :=
    hsum S (fun v hv => (hmem v).2 (Or.inl hv)) Av hplace (cupZ hc' hB x y) (fun g k n hn n' hn' => by
      change vecPair D.R.r β (x.1 (g * n)) (repOn ρ κ⁻¹ Y' (g * n) (y.1 (k * n'))) =
        vecPair D.R.r β (x.1 g) (repOn ρ κ⁻¹ Y' g (y.1 k))
      rw [x.2.2, y.2.2, (hxN hn).1, (hyN hn').1, map_zero, map_zero, add_zero, add_zero, map_mul,
        Module.End.mul_apply, (hyN hn).2]) (fun v => locZ (Av v) (cupZ hc' hB x y)) fun _ _ _ => rfl
  have h1 : ∑ v ∈ S, t (Av v) = t (Av p) + t (Av pb) := by
    refine Finset.sum_eq_add_of_mem p pb ((hmem _).2 (Or.inr (Or.inr ((hQ' _).2 (Or.inr (over_refl _))))))
      ((hmem _).2 (Or.inr (Or.inr ((hQ' _).2 (Or.inr (Or.inr hpb)))))) hne fun v hv hv' => ?_
    rw [hAv v hv'.2]
    have : (Submodule.Quotient.mk (locZ (N.plOm.1 v) (cupZ hc' hB x y)) : H2 _) = 0 := by
      by_cases e : v ∈ placesOver D.host.E (X.l i)
      · have h := hxloc v
        unfold Formalism.GaloisCohomology.bkCond at h
        rw [if_pos (show ((X.l i : ℕ) : 𝓞 D.host.E) ∈ v.asIdeal from e)] at h
        obtain ⟨c, hc1, hc2⟩ := hy.2.2 v e (restrictCocycles1 _ _ continuous_subtype_val x) h
        rw [Submodule.Quotient.mk_eq_zero]
        refine (separated_dvr_second_cohomology_mem _ _).2 ⟨c, hc1.continuous, ?_⟩
        funext ⟨g, h⟩
        exact (hc2 g h).symm
      · obtain ⟨m, hm⟩ := hy.2.1 v (by
          rcases (hmem v).1 hv with e' | e' | e'
          · exact absurd e' e
          · exact Or.inl e'
          · exact Or.inr (((hQ' v).1 e').resolve_right fun o => ((hover v).1 o).elim hv'.1 hv'.2))
        exact loc_eq_zero hc' hB x y _ m hm
    change inv _ _ = 0
    rw [this, map_zero]
  rw [h0, hAb, hAv p hne] at h1
  simp only [t] at h1
  rw [e1, e2, ← sub_eq_add_neg, ← mul_sub, eq_comm, Units.mul_right_eq_zero, sub_eq_zero] at h1
  exact h1
end GlobalTheory.NewRecip
