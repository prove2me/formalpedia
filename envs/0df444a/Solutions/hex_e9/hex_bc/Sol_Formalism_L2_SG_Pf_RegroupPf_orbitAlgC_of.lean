-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.orbitAlgC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:10:49.753271+00:00
-- url     : https://prove2.me/submissions/21f0a289-41b8-4d41-b62c-4c7652281abb

import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_42.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfOrbitAlg
import Theorems.hex_2e.hex_9a.Thm_Formalism_L2_SG_Pf_RegroupPf_nlam_srat
import Theorems.hex_15.hex_18.Thm_Formalism_L2_SG_Pf_RegroupPf_ptL_spec
import Theorems.hex_ff.hex_35.Thm_Formalism_L2_SG_Pf_RegroupPf_grel_out
import Theorems.hex_44.hex_70.Thm_Formalism_L2_SG_Pf_RegroupPf_liftN_spec
import Theorems.hex_e0.hex_21.Thm_Formalism_L2_SG_Pf_RegroupPf_liftN_eq
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_dd.hex_c5.Thm_Formalism_L2_SG_TermOp_Vanish_ratLink_unique
import Theorems.hex_ab.hex_26.Thm_Formalism_L2_SG_TermOp_ratLink_mem
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D}
variable (Y : Full X) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution (hK : Formalism.L2.SG.TermOp.Vanish.NilradicalConjLevel) (hC : TermCarC) (hS : StabNC) : OrbitAlgC := by
  intro D X Y u u' hH ρ ρ'
  have hKg : X.LevelSubgroupCharacter := Y.hK
  let lift : NOgrp Y u ρ → X.B.I.GA := fun n => liftN Y u ρ (n : X.B.I.Ginf)
  have hsp : ∀ n : NOgrp Y u ρ, ∃ m, RatLink X (lift n) m ∧ (n : X.B.I.Ginf) = (lift n).1 ∧
      m ∈ NLam ((Y.cs u).lamOf ρ) (lf D (X.Fu u)) := fun n => liftN_spec Y u ρ n.2

  have hlK : ∀ n : NOgrp Y u ρ,
      (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)⁻¹ * (lift n).2 * (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u) ∈ X.K2 := by
    intro n
    obtain ⟨m, hm, -, hmN⟩ := hsp n
    exact (hK D X Y u ρ (lift n) m hmN hm).1
  refine ⟨NOgrp Y u ρ, lift, rfl, ?_, ?_, fun n => (hsp n).choose_spec.2.1.symm, ?_, ?_, ?_, hlK, ?_, ?_, ?_⟩
  ·
    refine Function.Injective.countable (f := fun n : NOgrp Y u ρ =>
      (⟨lift n, ratLink_mem X (hsp n).choose_spec.1⟩ : Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I)) ?_
    intro a b hab
    have e : lift a = lift b := congrArg Subtype.val hab
    apply Subtype.ext
    calc (a : X.B.I.Ginf) = (lift a).1 := (hsp a).choose_spec.2.1
      _ = (lift b).1 := by rw [e]
      _ = b := (hsp b).choose_spec.2.1.symm
  ·
    have : Countable (GamCol (Y.cs u) (Y.cs u') ρ ρ') :=
      Function.Injective.countable (f := fun γ : GamCol (Y.cs u) (Y.cs u') ρ ρ' =>
        (⟨γ.1, γ.2.1⟩ : Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I)) (fun a b h => Subtype.ext (congrArg (fun z : Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I => (z : X.B.I.GA)) h))
    infer_instance
  ·
    show liftN Y u ρ ((1 : X.B.I.GA).1) = 1
    exact liftN_eq Y u ρ (ratLink_one X) (Formalism.L2.SG.Pf.nlam_one _ _)
  ·
    intro n m
    obtain ⟨a, ha, hn1, haN⟩ := hsp n
    obtain ⟨b, hb, hm1, hbN⟩ := hsp m
    have e : ((n * m : NOgrp Y u ρ) : X.B.I.Ginf) = (lift n * lift m).1 := by
      show (n : X.B.I.Ginf) * m = (lift n).1 * (lift m).1
      rw [← hn1, ← hm1]
    show liftN Y u ρ ((n * m : NOgrp Y u ρ) : X.B.I.Ginf) = lift n * lift m
    rw [e]
    exact liftN_eq Y u ρ (Formalism.L2.SG.TermOp.Vanish.ratLink_mul X ha hb) (Formalism.L2.SG.Pf.nlam_mul haN hbN)
  ·
    intro n
    obtain ⟨m, hm, -, hmN⟩ := hsp n
    exact nlam_srat u _ hm hmN
  ·
    intro c
    obtain ⟨p, hp⟩ := hC D X Y u u' hH ρ ρ' (ColCl.pt (Y.cs u) (Y.cs u') c) (Quotient.out c).2
    let t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') :=
      ⟨_, (Y.cs u).lam_mem ρ, _, (Y.cs u').lam_mem ρ', Quot.mk _ p⟩
    obtain ⟨n, hn, n', hn', he⟩ := grel_out p
    have hxn : RatLink X (ptL n) n := ptL_spec hn.1.1
    have hxn' : RatLink X (ptL n') n' := ptL_spec hn'.1.1
    have htpt : t.pt = ptL n * p.1.1 * ptL n' := by
      have h1 : RatLink X t.pt t.lin := t.rep.2.1
      have h2 : RatLink X (ptL n * p.1.1 * ptL n') t.lin := by
        show RatLink X _ (Quot.out (Quot.mk _ p)).1.2
        rw [he]
        exact Formalism.L2.SG.TermOp.Vanish.ratLink_mul X (Formalism.L2.SG.TermOp.Vanish.ratLink_mul X hxn p.2.1) hxn'
      exact Formalism.L2.SG.TermOp.Vanish.ratLink_unique X h1 h2
    have k1 := (hK D X Y u ρ (ptL n) n hn hxn).1
    have k2 := (hK D X Y u' ρ' (ptL n') n' hn' hxn').1
    have kγ : kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) p.1.1 ∈ X.K2 := by
      rw [hp]; exact (Quotient.out c).2.2
    have hmem : ((ptL n)⁻¹ : X.B.I.GA).1 ∈ NOgrp Y u ρ :=
      ⟨(ptL n)⁻¹, n⁻¹, Formalism.L2.SG.TermOp.Vanish.ratLink_inv X hxn, rfl, Formalism.L2.SG.Pf.nlam_inv hn⟩
    refine ⟨t, ⟨rfl, rfl, ?_⟩, ⟨((ptL n)⁻¹ : X.B.I.GA).1, hmem⟩, ?_⟩
    · rw [htpt]
      have e : kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) (ptL n * p.1.1 * ptL n') =
          ((((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)⁻¹ * (ptL n).2 * (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)) *
            kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) p.1.1 *
            ((((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u')⁻¹ * (ptL n').2 * (((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u')) := by
        simp only [kOf, Prod.snd_mul]; group
      rw [e]
      exact hKg.2.1 _ (hKg.2.1 _ k1 _ kγ) _ k2
    · have hl : lift ⟨((ptL n)⁻¹ : X.B.I.GA).1, hmem⟩ = (ptL n)⁻¹ :=
        liftN_eq Y u ρ (Formalism.L2.SG.TermOp.Vanish.ratLink_inv X hxn) (Formalism.L2.SG.Pf.nlam_inv hn)
      rw [hl, htpt, ← hp]
      have e : ((ptL n)⁻¹ * (ptL n * p.1.1 * ptL n'))⁻¹ * p.1.1 = (ptL n')⁻¹ := by group
      rw [e]
      exact (Srat X u').inv_mem (nlam_srat u' _ hxn' hn')
  ·
    intro t t' m ht ht' hs
    obtain ⟨Λ1, m1, Λ1', m1', c1⟩ := t
    obtain ⟨Λ2, m2, Λ2', m2', c2⟩ := t'
    obtain ⟨l1, l1', k1⟩ := ht
    obtain ⟨l2, l2', k2⟩ := ht'
    simp only at l1 l1' l2 l2'
    subst l1 l1' l2 l2'
    change kOf X u u' _ _ (Quot.out c1).1.1 ∈ X.K2 at k1
    change kOf X u u' _ _ (Quot.out c2).1.1 ∈ X.K2 at k2
    change (lift m * (Quot.out c1).1.1)⁻¹ * (Quot.out c2).1.1 ∈ Srat X u' at hs
    obtain ⟨nm, hnm, -, hnmN⟩ := hsp m
    set r1 := Quot.out c1 with hr1
    set r2 := Quot.out c2 with hr2
    have hRL : RatLink X ((lift m * r1.1.1)⁻¹ * r2.1.1) ((nm * r1.1.2)⁻¹ * r2.1.2) :=
      Formalism.L2.SG.TermOp.Vanish.ratLink_mul X
        (Formalism.L2.SG.TermOp.Vanish.ratLink_inv X (Formalism.L2.SG.TermOp.Vanish.ratLink_mul X hnm r1.2.1)) r2.2.1
    have hiso : (nm * r1.1.2)⁻¹ * r2.1.2 ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mul_mem _ hnmN.1.1 r1.2.2.1)) r2.2.2.1
    have hk : (((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u')⁻¹ * ((lift m * r1.1.1)⁻¹ * r2.1.1).2 *
        (((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u') ∈ X.K2 := by
      have e : (((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u')⁻¹ * ((lift m * r1.1.1)⁻¹ * r2.1.1).2 *
          (((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u') =
          (kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) r1.1.1)⁻¹ *
            ((((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)⁻¹ * (lift m).2 * (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u))⁻¹ *
            kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) r2.1.1 := by
        simp only [kOf, Prod.snd_mul, Prod.snd_inv]; group
      rw [e]
      exact hKg.2.1 _ (hKg.2.1 _ (hKg.2.2.1 _ k1) _ (hKg.2.2.1 _ (hlK m))) _ k2
    have hσ := hS D X Y u u' hH ρ' _ _ hRL hiso hs hk
    have hc : c1 = c2 := by
      rw [← Quot.out_eq c1, ← Quot.out_eq c2]
      exact Quot.sound ⟨nm, hnmN, (nm * r1.1.2)⁻¹ * r2.1.2, hσ, by
        show r2.1.2 = nm * r1.1.2 * ((nm * r1.1.2)⁻¹ * r2.1.2)
        group⟩
    subst hc
    rfl
  ·
    intro t ht
    ext y
    simp only [ROinf, ROset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, mm, hx, rfl, hmm, hconj⟩
      have hmm' : mm ∈ NLam ((Y.cs u).lamOf ρ) (lf D (X.Fu u)) := ht.1 ▸ hmm
      have hmem : x.1 ∈ NOgrp Y u ρ := ⟨x, mm, hx, rfl, hmm'⟩
      refine ⟨⟨x.1, hmem⟩, rfl, ?_⟩
      have hl : lift ⟨x.1, hmem⟩ = x := liftN_eq Y u ρ hx hmm'
      rw [hl]
      have h3 := Formalism.L2.SG.TermOp.Vanish.ratLink_mul X
        (Formalism.L2.SG.TermOp.Vanish.ratLink_inv X (Formalism.L2.SG.TermOp.Vanish.ratLink_mul X hx t.rep.2.1)) t.rep.2.1
      refine nlam_srat u' t.lam' h3 ?_
      have e : (mm * t.rep.1.2)⁻¹ * t.rep.1.2 = (t.lin⁻¹ * mm * t.lin)⁻¹ := by
        show (mm * t.lin)⁻¹ * t.lin = _
        group
      rw [e]
      exact Formalism.L2.SG.Pf.nlam_inv hconj
    · rintro ⟨n, rfl, hs⟩
      obtain ⟨nm, hnm, hn1, hnmN⟩ := hsp n
      refine ⟨lift n, nm, hnm, hn1, ht.1 ▸ hnmN, ?_⟩
      have hRL : RatLink X ((lift n * t.pt)⁻¹ * t.pt) ((nm * t.lin)⁻¹ * t.lin) :=
        Formalism.L2.SG.TermOp.Vanish.ratLink_mul X
          (Formalism.L2.SG.TermOp.Vanish.ratLink_inv X (Formalism.L2.SG.TermOp.Vanish.ratLink_mul X hnm t.rep.2.1)) t.rep.2.1
      have hiso : (nm * t.lin)⁻¹ * t.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mul_mem _ hnmN.1.1 t.rep.2.2.1)) t.rep.2.2.1
      have hk : (((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u')⁻¹ * ((lift n * t.pt)⁻¹ * t.pt).2 *
          (((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u') ∈ X.K2 := by
        have e : (((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u')⁻¹ * ((lift n * t.pt)⁻¹ * t.pt).2 *
            (((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u') =
            (kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) t.pt)⁻¹ *
              ((((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)⁻¹ * (lift n).2 * (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u))⁻¹ *
              kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) t.pt := by
          simp only [kOf, Prod.snd_mul, Prod.snd_inv]; group
        rw [e]
        exact hKg.2.1 _ (hKg.2.1 _ (hKg.2.2.1 _ ht.2.2) _ (hKg.2.2.1 _ (hlK n))) _ ht.2.2
      have hσ := hS D X Y u u' hH ρ' _ _ hRL hiso hs hk
      have e : t.lin⁻¹ * nm * t.lin = ((nm * t.lin)⁻¹ * t.lin)⁻¹ := by group
      rw [e, ← ht.2.1]
      exact Formalism.L2.SG.Pf.nlam_inv hσ
end Formalism.L2.SG.Pf.RegroupPf
