-- Prove2me | solution 1 for UpperTheory.V.Z.J.unrLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:04:24.684898+00:00
-- url     : https://prove2.me/submissions/a19b1cba-4054-481f-a733-dfe5076964ee

import Definitions.hex_83.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_UnitStep
import Definitions.hex_33.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_DecZhat
import Definitions.hex_19.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UlZero
import Definitions.hex_50.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_UnrLow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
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
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_2c.hex_83.Thm_UpperTheory_Reformulated_B_Rb1_ul_zero
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_27.hex_bb.Thm_UpperTheory_V_GC_decZhat
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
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
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Z.J Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V
section SlopeTestRemainingChoices
variable {D N : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [AddCommGroup N]
private theorem ul_top (I : Subgroup D) (φ : D) (h : (I ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤)
    (S : Subgroup D) (hS : IsClosed (S : Set D)) (hI : I ≤ S) (hφ : φ ∈ S) (s : D) : s ∈ S := by
  have := Subgroup.topologicalClosure_minimal _ (sup_le hI ((Subgroup.zpowers_le).2 hφ)) hS
  rw [h] at this
  exact this (Subgroup.mem_top s)
private theorem ul_lc (ρ : Representation ℤ D N) (ho : IsOpen (ρ.ker : Set D)) : IsLocallyConstant ρ := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨(fun x => g⁻¹ * x) ⁻¹' ρ.ker, ho.preimage (by fun_prop), by simp, fun x hx => ?_⟩
  have h : ρ (g⁻¹ * x) = 1 := hx
  calc ρ x = ρ (g * (g⁻¹ * x)) := by rw [mul_inv_cancel_left]
    _ = ρ g := by rw [map_mul, h, mul_one]
omit [TopologicalSpace D] [IsTopologicalGroup D] in
private theorem ul_mul (ρ : Representation ℤ D N) (s t : D) (y : N) : ρ (s * t) y = ρ s (ρ t y) := by
  rw [map_mul]; rfl
private theorem ul_zero (ρ : Representation ℤ D N) (I : Subgroup D) (φ : D)
    (h : (I ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤) (z : D → N) (hz : z ∈ Zc ρ) (hI : ∀ s ∈ I, z s = 0)
    (hφ : z φ = 0) (s : D) : z s = 0 :=
  _root_.UpperTheory.Reformulated.B.Rb1.ul_zero ρ I φ h z hz hI hφ s
private theorem ul_ex [Finite N] (ρ : Representation ℤ D N) (ho : IsOpen (ρ.ker : Set D)) (I : Subgroup D) [hn : I.Normal] (φ : D)
    (h : (I ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤)
    (hd : ∀ n : ℕ, 0 < n → ∃ d : D →* Multiplicative (ZMod n), IsLocallyConstant d ∧ (∀ s ∈ I, d s = 1) ∧
      d φ = Multiplicative.ofAdd 1)
    (x : N) (hx : ∀ s ∈ I, ρ s x = x) : ∃ z ∈ Zc ρ, (∀ s ∈ I, z s = 0) ∧ z φ = x := by
  have inv1 : ∀ s y, ρ s (ρ s⁻¹ y) = y := fun s y => by rw [← ul_mul, mul_inv_cancel, map_one]; rfl
  have inv2 : ∀ s y, ρ s⁻¹ (ρ s y) = y := fun s y => by rw [← ul_mul, inv_mul_cancel, map_one]; rfl
  have stab : ∀ s y, (∀ j ∈ I, ρ j y = y) → ∀ j ∈ I, ρ j (ρ s y) = ρ s y := fun s y hy j hj => by
    have h1 := hy _ (hn.conj_mem j hj s⁻¹)
    rw [inv_inv, ul_mul, ul_mul] at h1
    have h2 := congrArg (ρ s) h1
    rwa [inv1] at h2
  let T : Equiv.Perm N :=
    { toFun := fun y => x + ρ φ y
      invFun := fun y => ρ φ⁻¹ (y - x)
      left_inv := fun y => by simp only [add_sub_cancel_left, inv2]
      right_inv := fun y => by simp only [inv1, add_sub_cancel] }
  have hg : ∀ u : Subgroup.zpowers T, u ∈ Subgroup.zpowers (⟨T, Subgroup.mem_zpowers T⟩ : Subgroup.zpowers T) := by
    rintro ⟨_, k, rfl⟩
    exact ⟨k, rfl⟩
  obtain ⟨d, hd1, hd2, hd3⟩ := hd (Nat.card (Subgroup.zpowers T)) Nat.card_pos
  obtain ⟨τ, t1, t2, t3⟩ : ∃ τ : D →* Equiv.Perm N, IsLocallyConstant τ ∧ (∀ s ∈ I, τ s = 1) ∧ τ φ = T := by
    let e := (Subgroup.zpowers T).subtype.comp (zmodMulEquivOfGenerator hg rfl).toMonoidHom
    refine ⟨e.comp d, hd1.comp e, fun s hs => ?_, ?_⟩
    · rw [MonoidHom.comp_apply, hd2 s hs, map_one]
    · rw [MonoidHom.comp_apply, hd3]
      exact congrArg Subtype.val (zmodMulEquivOfGenerator_apply_ofAdd_one hg rfl)
  let S : Subgroup D :=
    { carrier := {s | ∃ a, (∀ j ∈ I, ρ j a = a) ∧ ∀ y, (∀ j ∈ I, ρ j y = y) → τ s y = a + ρ s y}
      one_mem' := ⟨0, fun j _ => map_zero _, fun y _ => by simp⟩
      mul_mem' := fun {s t} ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ =>
        ⟨a + ρ s b, fun j hj => by rw [map_add, ha j hj, stab s b hb j hj], fun y hy => by
          rw [map_mul, Equiv.Perm.mul_apply, hb' y hy,
            ha' _ (fun j hj => by rw [map_add, hb j hj, stab t y hy j hj]), map_add, ul_mul, add_assoc]⟩
      inv_mem' := fun {s} ⟨a, ha, ha'⟩ =>
        ⟨-ρ s⁻¹ a, fun j hj => by rw [map_neg, stab _ a ha j hj], fun y hy => by
          rw [map_inv, Equiv.Perm.inv_eq_iff_eq,
            ha' _ (fun j hj => by rw [map_add, map_neg, stab _ a ha j hj, stab _ y hy j hj]),
            map_add, map_neg, inv1, inv1, add_neg_cancel_left]⟩ }
  have hS : ∀ s, s ∈ S := by
    refine ul_top I φ h S ?_ (fun s hs => ⟨0, fun j _ => map_zero _, fun y hy => ?_⟩) ⟨x, hx, fun y _ => ?_⟩
    · exact isOpen_compl_iff.1 (t1.prodMk (ul_lc ρ ho)
        {p | ∃ a, (∀ j ∈ I, ρ j a = a) ∧ ∀ y, (∀ j ∈ I, ρ j y = y) → p.1 y = a + p.2 y}ᶜ)
    · rw [t2 s hs, hy s hs, zero_add]; rfl
    · rw [t3]; rfl
  refine ⟨fun s => τ s 0, ⟨t1.comp fun p => p 0, fun s t => ?_⟩, fun s hs => ?_, ?_⟩
  · obtain ⟨a, -, ha'⟩ := hS s
    obtain ⟨b, hb, hb'⟩ := hS t
    have h0 : ∀ j ∈ I, ρ j 0 = 0 := fun j _ => map_zero _
    show τ (s * t) 0 = τ s 0 + ρ s (τ t 0)
    rw [map_mul, Equiv.Perm.mul_apply, hb' 0 h0, map_zero, add_zero, ha' b hb, ha' 0 h0, map_zero, add_zero]
  · show τ s 0 = 0
    rw [t2 s hs]; rfl
  · show τ φ 0 = x
    rw [t3]
    show x + ρ φ 0 = x
    rw [map_zero, add_zero]
private theorem ul_abs [Finite N] (ρ : Representation ℤ D N) (ho : IsOpen (ρ.ker : Set D)) (I : Subgroup D) [I.Normal] (φ : D)
    (h : (I ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤)
    (hd : ∀ n : ℕ, 0 < n → ∃ d : D →* Multiplicative (ZMod n), IsLocallyConstant d ∧ (∀ s ∈ I, d s = 1) ∧
      d φ = Multiplicative.ofAdd 1) :
    ∃ Z : AddSubgroup (D → N), Finite Z ∧ (Z : Set _) ⊆ Zc ρ ∧ (∀ Y : N, (fun s => ρ s Y - Y) ∈ Z) ∧
      (∀ z ∈ Z, ∃ Y : N, ∀ s ∈ I, z s = ρ s Y - Y) ∧ Nat.card N ≤ Nat.card Z := by
  have hsub : ∀ {a b : D → N}, a ∈ Zc ρ → b ∈ Zc ρ → a - b ∈ Zc ρ := fun {a b} ha hb =>
    ⟨ha.1.sub hb.1, fun s t => by
      simp only [Pi.sub_apply, ha.2 s t, hb.2 s t, map_sub]; abel⟩
  have h0 : (0 : D → N) ∈ Zc ρ := ⟨IsLocallyConstant.const 0, fun s t => by simp⟩
  let Z : AddSubgroup (D → N) := AddSubgroup.ofSub {z | z ∈ Zc ρ ∧ ∃ Y : N, ∀ s ∈ I, z s = ρ s Y - Y}
    ⟨0, h0, 0, fun s _ => by simp⟩
    (fun a ⟨ha, Y, hY⟩ b ⟨hb, Y', hY'⟩ => by
      rw [← sub_eq_add_neg]
      refine ⟨hsub ha hb, Y - Y', fun s hs => ?_⟩
      rw [Pi.sub_apply, hY s hs, hY' s hs, map_sub]; abel)
  have hcob : ∀ Y : N, (fun s => ρ s Y - Y) ∈ Z := fun Y =>
    ⟨⟨(ul_lc ρ ho).comp fun p => p Y - Y, fun s t => by
      simp only [ul_mul, map_sub]; abel⟩, Y, fun _ _ => rfl⟩
  have hfin : Finite Z := by
    refine Finite.of_injective (fun z : Z => (z.2.2.choose, z.1 φ)) fun a b hab => Subtype.ext ?_
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hab
    refine sub_eq_zero.1 (funext (ul_zero ρ I φ h _ (hsub a.2.1 b.2.1) (fun s hs => ?_) (sub_eq_zero.2 e2)))
    have e1' : a.2.2.choose = b.2.2.choose := e1
    rw [Pi.sub_apply, a.2.2.choose_spec s hs, b.2.2.choose_spec s hs, e1', sub_self]
  refine ⟨Z, hfin, fun z hz => hz.1, hcob, fun z hz => hz.2, ?_⟩
  let r : Z →+ (I → N) := AddMonoidHom.mk' (fun z s => z.1 s.1) fun _ _ => rfl
  let π : N →+ (I → N) := AddMonoidHom.mk' (fun Y s => ρ s.1 Y - Y) fun a b => funext fun s => by
    simp only [map_add, Pi.add_apply]; abel
  have hr : r.range = π.range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨Y, hY⟩ := z.2.2
      exact ⟨Y, funext fun s => (hY s.1 s.2).symm⟩
    · rintro _ ⟨Y, rfl⟩
      exact ⟨⟨_, hcob Y⟩, rfl⟩
  have hk : Nat.card π.ker ≤ Nat.card r.ker := by
    have hex : ∀ x : π.ker, ∃ z : r.ker, z.1.1 φ = x.1 := fun x => by
      obtain ⟨z, z1, z2, z3⟩ := ul_ex ρ ho I φ h hd x.1 fun s hs => sub_eq_zero.1 (congrFun x.2 ⟨s, hs⟩)
      exact ⟨⟨⟨z, z1, 0, fun s hs => by rw [z2 s hs]; simp⟩, funext fun s => z2 s.1 s.2⟩, z3⟩
    choose f hf using hex
    exact Nat.card_le_card_of_injective f fun a b hab => Subtype.ext (by rw [← hf a, ← hf b, hab])
  rw [← π.ker.card_mul_index, ← r.ker.card_mul_index, AddSubgroup.index_ker, AddSubgroup.index_ker, hr]
  exact Nat.mul_le_mul_right _ hk
end SlopeTestRemainingChoices
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Z.J Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V
namespace UpperTheory.V.Z.J
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (A : ValuationSubring Ω) (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)), IsPlaceOver A v → ∀ (N : Type) [AddCommGroup N] [Finite N] (ρ : Representation ℤ (Dec (F := F) A) N), IsOpen (ρ.ker : Set (Dec (F := F) A)) → ∃ Z : AddSubgroup (Dec (F := F) A → N), Finite Z ∧ (Z : Set _) ⊆ Zc ρ ∧ (∀ Y : N, (fun s => ρ s Y - Y) ∈ Z) ∧ (∀ z ∈ Z, ∃ Y : N, ∀ s : Dec (F := F) A, s.1 ∈ Ine (F := F) A → z s = ρ s Y - Y) ∧ Nat.card N ≤ Nat.card Z := by
  intro F Ω _ _ _ _ _ A v hA N _ _ ρ ho
  obtain ⟨φ, -, h1, h2⟩ := GC.decZhat F Ω v A hA
  haveI : ((Ine (F := F) A).subgroupOf (Dec (F := F) A)).Normal := ⟨fun n hn g => conj_mem_Ine g.2 hn⟩
  exact ul_abs ρ ho _ φ h1 h2
end UpperTheory.V.Z.J
