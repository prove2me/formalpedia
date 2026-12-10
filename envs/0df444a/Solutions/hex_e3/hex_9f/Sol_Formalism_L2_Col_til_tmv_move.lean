-- Prove2me | solution 1 for Formalism.L2.Col.til_tmv_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:13:39.381479+00:00
-- url     : https://prove2.me/submissions/8d4c0b83-513a-4316-99af-077ecdde51d3

import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
import Definitions.hex_8b.hex_3b.Def_Formalism_LocalToGlobal_Columns_TiedXpT
import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_Columns_TiedTilB
import Theorems.hex_7b.hex_d4.Thm_Formalism_L2_Col_til_tmv_padL_cs
import Theorems.hex_8c.hex_db.Thm_Formalism_L2_Col_til_tmv_padL_last
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3d.hex_fc.Thm_Formalism_L2_Col_DecoSet_dia_one
import Theorems.hex_d8.hex_bf.Thm_Formalism_L2_Col_decoOf_ptOf
import Theorems.hex_71.hex_61.Thm_Formalism_L2_Col_padA_mem_UAd
import Theorems.hex_2c.hex_b6.Thm_Formalism_L2_Col_rlc_rel_of_orbit
import Theorems.hex_c5.hex_28.Thm_Formalism_L2_Col_til_tmv_decoOfD
import Theorems.hex_fc.hex_5c.Thm_Formalism_L2_Col_til_tmv_eq_padM
import Theorems.hex_6b.hex_b1.Thm_Formalism_L2_Col_til_tmv_lastIdx
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.Col
theorem _root_.solution (hc : CMData F E) {N n : ℕ} (hN : N = n + 1) [NeZero N] [NeZero n] (ST SG : Finset (Pl E))
    (H : Subgroup (GLG E N SG)) (c₀ : DiaG E ST) {pi : 𝓞 E} (h0 : pi ≠ 0)
    (hcP : ∀ P : ST, ((c₀ P : (𝓞 E ⧸ P.1.asIdeal)ˣ) : 𝓞 E ⧸ P.1.asIdeal) = Ideal.Quotient.mk P.1.asIdeal (cO E pi))
    (hw : ∀ w : SG, pi - 1 ∈ w.1.asIdeal) (hS' : DecoPtSurj hc n (∅ : Finset (Pl E)) SG) (hS : DecoPtSurj hc N ST SG)
    (d' : DecoSet E n ∅ SG) (e : DecoSet E N ST SG) (a : UF E N × H)
    (ha : a • e = (DecoSet.tilH (ST := ST) hN pi d').res (Finset.Subset.refl _)) :
    ∃ κ : levU hc N ST SG H, levRed hc N ST SG H κ = a.2 ∧
      ∀ g : GL (Fin N) (E ⊗[F] Formalism.L2.Herm.Af F),
        g.1 * (LinearMap.toMatrix' (padL E n N)).map (iA F E) =
          (LinearMap.toMatrix' (padL E n N)).map (iA F E) * (ptOfD hc n ∅ SG 1 d').1.1 →
        g.1 *ᵥ (fun j => iA F E ((Pi.single (lastIdx N) (algebraMap (𝓞 E) E pi) : Fin N → E) j)) =
          (fun j => iA F E ((Pi.single (lastIdx N) (algebraMap (𝓞 E) E pi) : Fin N → E) j)) →
        bc (iA F E) ((ratEquiv hc N).symm a.1).1 * (ptOfD hc N ST SG c₀ e).1 = g * κ.1 := by
  subst hN
  have hy' : decoOf (∅ : Finset (Pl E)) SG (ptOfD hc n ∅ SG 1 d').1 = d' := by
    unfold ptOfD
    rw [decoOf_ptOf hc n ∅ SG hS', inv_one, DecoSet.dia_one]
  have hy : decoOf ST SG (ptOfD hc (n + 1) ST SG c₀ e).1 = e.dia c₀⁻¹ := by
    unfold ptOfD
    rw [decoOf_ptOf hc (n + 1) ST SG hS]
  have ha' : a • e = DecoSet.til (ST := ST) pi d' := ha
  have h1 := til_tmv_decoOfD ST SG hc (ptOfD hc n ∅ SG 1 d').2 c₀ hcP hw
  rw [hy', ← ha'] at h1
  have h2 : decoOf ST SG (padA F E n (ptOfD hc n ∅ SG 1 d').1) = a • decoOf ST SG (ptOfD hc (n + 1) ST SG c₀ e).1 := by
    rw [hy]
    have h3 := congrArg (fun t => DecoSet.dia c₀⁻¹ t) h1
    have h4 : (decoOfD (n + 1) ST SG c₀ (padA F E n (ptOfD hc n ∅ SG 1 d').1)).dia c₀⁻¹ =
        decoOf ST SG (padA F E n (ptOfD hc n ∅ SG 1 d').1) := DecoSet.dia_inv_dia c₀ _
    exact h4.symm.trans h3
  obtain ⟨γ, k, hγ, hk, hx⟩ := rlc_rel_of_orbit hc (n + 1) ST SG H
    (x := ⟨padA F E n (ptOfD hc n ∅ SG 1 d').1, padA_mem_UAd hc (ptOfD hc n ∅ SG 1 d').2⟩) (y := ptOfD hc (n + 1) ST SG c₀ e) a h2
  refine ⟨k, hk, fun g hg1 hg2 => ?_⟩
  have hγ' : (ratEquiv hc (n + 1)).symm a.1 = γ := (MulEquiv.symm_apply_eq _).2 hγ.symm
  have hp : algebraMap (𝓞 E) E pi ≠ 0 := by
    intro hz
    exact h0 (RingOfIntegers.ext (by simpa using hz))
  have hg : g = padA F E n (ptOfD hc n ∅ SG 1 d').1 := by
    apply Units.ext
    refine til_tmv_eq_padM _ (til_tmv_padL_cs n (iA F E)) (til_tmv_padL_last n (iA F E)) _ ?_ ?_ _ _ hg1 hg2
    · intro j
      rw [til_tmv_lastIdx, Pi.single_eq_of_ne (Fin.castSucc_ne_last j), map_zero]
    · rw [til_tmv_lastIdx, Pi.single_eq_same]
      exact hp.isUnit.map (iA F E)
  rw [hγ', hg]
  have hx' : padA F E n (ptOfD hc n ∅ SG 1 d').1 = bc (iA F E) (γ : GL (Fin (n + 1)) E) * (ptOfD hc (n + 1) ST SG c₀ e).1 * (k.1)⁻¹ := hx
  rw [hx', inv_mul_cancel_right]
end Formalism.L2.Col
