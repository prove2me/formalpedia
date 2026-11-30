-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCntCommon.coordL_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:01:30.296715+00:00
-- url     : https://prove2.me/submissions/20a598a5-084b-4a4a-acb6-7d0faa7c671c

import Definitions.hex_ba.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemSpanOfSharp
import Definitions.hex_3e.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_CoordLHolds
import Theorems.hex_f2.hex_90.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_mmInt_L
import Theorems.hex_ed.hex_54.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_isomD_iff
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
import Theorems.hex_0d.hex_5a.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_coordW_comp
import Theorems.hex_7d.hex_6f.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_dl_succ_unit
import Theorems.hex_2d.hex_1b.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_dl_zero_two
import Theorems.hex_ee.hex_c1.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_gam_image
import Theorems.hex_1e.hex_b2.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_gam_sep
import Theorems.hex_d8.hex_64.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_graph_transport
import Theorems.hex_ea.hex_bf.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_omP_mem
import Theorems.hex_c5.hex_e6.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_z_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_1b.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_gam_image__8512a0bf873d
import Theorems.hex_c2.hex_72.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_gam_sep__fe1b58f45d68
import Theorems.hex_f1.hex_b6.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_om__mem_d7c7ecb5d1bb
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


section
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
section Parts
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
private theorem map_mkW_inverse_smul_of_sendsTo {f₁ f₂ : Fin (r + 1) → V} (φ : H.Wb f₁ ≃ₗ[E] H.Wb f₂) {D₁ D₂ : E}
    (hD₁ : IsUnit D₁) (hD₂ : IsUnit D₂) {v₁ v₂ : V} (h₁ : v₁ ∈ H.perp (H.X f₁))
    (h₂ : v₂ ∈ H.perp (H.X f₂)) (hS : H.SendsTo (φ : H.Wb f₁ →ₗ[E] H.Wb f₂) D₂ D₁ v₁ v₂)
    (k₁ : Ring.inverse D₁ • v₁ ∈ H.perp (H.X f₁)) (k₂ : Ring.inverse D₂ • v₂ ∈ H.perp (H.X f₂)) :
    φ (H.mkW f₁ ⟨Ring.inverse D₁ • v₁, k₁⟩) = H.mkW f₂ ⟨Ring.inverse D₂ • v₂, k₂⟩ := by
  obtain ⟨u₁, rfl⟩ := hD₁
  obtain ⟨u₂, rfl⟩ := hD₂
  have S := hS ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ rfl rfl
  simp only [LinearEquiv.coe_coe] at S
  have e₁ : (⟨Ring.inverse (u₁ : E) • v₁, k₁⟩ : H.perp (H.X f₁)) =
      Ring.inverse (u₁ : E) • (⟨v₁, h₁⟩ : H.perp (H.X f₁)) := rfl
  have e₂ : (⟨Ring.inverse (u₂ : E) • v₂, k₂⟩ : H.perp (H.X f₂)) =
      Ring.inverse (u₂ : E) • (⟨v₂, h₂⟩ : H.perp (H.X f₂)) := rfl
  rw [e₁, e₂, map_smul, map_smul, map_smul, Ring.inverse_unit, Ring.inverse_unit]
  have S' : φ (H.mkW f₁ ⟨v₁, h₁⟩) = ((u₂⁻¹ : Eˣ) * (u₁ : E)) • H.mkW f₂ ⟨v₂, h₂⟩ := by
    rw [mul_smul, ← S, smul_smul, Units.inv_mul, one_smul]
  rw [S', smul_smul, mul_left_comm, Units.inv_mul, mul_one]
private theorem hermSp_om_eq_om'_swap (f f' : Fin (r + 1) → V) : H.om f f' = H.om' f' f := by
  have hZ : H.Zhat f' f = (H.Zhat f f').transpose.map (M.L.cj : E →+* E) := by
    ext a b
    simp only [HermSp.Zhat, Matrix.of_apply, Matrix.map_apply, Matrix.transpose_apply]
    rw [H.h_herm]
    rfl
  have hA : ∀ b, (H.Zhat f' f).adjugate b (Fin.last r) =
      M.L.cj ((H.Zhat f f').adjugate (Fin.last r) b) := by
    intro b
    rw [hZ, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply,
      Matrix.map_apply, ← Matrix.adjugate_transpose, Matrix.transpose_apply]
    rfl
  simp only [HermSp.om, HermSp.om', hA]
end Parts
end Formalism.L2.SG.LocalCountModules.LocCntCommon
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
theorem _root_.solution : CoordL := by
  intro F _ _ _ E _ _ _ _ M _hOK hsplit r n V _ _ H _hn t₁ f₂ f₂' φ φ' hyp hDl hD₂ hint
  set t₂ : Term V M r := { abelian₂ := ⊥, f := f₂, f' := f₂', T := t₁.T, T' := t₁.T' } with ht₂
  have fr := hyp.1.1.2.1
  have fr' := hyp.1.1.2.2.1
  have hg₁ : GoodL H t₁ :=
    ⟨hsplit, ⟨fr.2.1, fr.2.2.1⟩, ⟨fr'.2.1, fr'.2.2.1⟩, dl_succ_unit hyp, hDl⟩
  have hg₂ : GoodL H t₂ := ⟨hsplit, hyp.2.1, hyp.2.2.1, hD₂, dl_zero_two hyp hDl⟩
  have hmm : MMInt H t₂ := mmInt_L H hg₂ fr.2.2.2.1 fr'.2.2.2.1 hint
  obtain ⟨hiso, hiso', -, hS, hS', -⟩ := hyp.2.2.2.1
  have hz : φ (H.mkW t₁.f ⟨_, z_mem H t₁.f t₁.T hg₁.2.1⟩) =
      H.mkW t₂.f ⟨_, z_mem H t₂.f t₂.T hg₂.2.1⟩ := by
    simpa using hyp.2.2.2.2.1 ⟨_, z_mem H t₁.f t₁.T hg₁.2.1⟩ ⟨_, z_mem H t₂.f t₂.T hg₂.2.1⟩ rfl rfl
  have hz' : φ' (H.mkW t₁.f' ⟨_, z_mem H t₁.f' t₁.T' hg₁.2.2.1⟩) =
      H.mkW t₂.f' ⟨_, z_mem H t₂.f' t₂.T' hg₂.2.2.1⟩ := by
    simpa using hyp.2.2.2.2.2 ⟨_, z_mem H t₁.f' t₁.T' hg₁.2.2.1⟩ ⟨_, z_mem H t₂.f' t₂.T' hg₂.2.2.1⟩ rfl rfl
  have ho : φ (H.mkW t₁.f ⟨_, omP_mem H t₁.f t₁.f' hg₁.2.2.2.1⟩) =
      H.mkW t₂.f ⟨_, omP_mem H t₂.f t₂.f' hg₂.2.2.2.1⟩ :=
    map_mkW_inverse_smul_of_sendsTo H φ hg₁.2.2.2.1 hg₂.2.2.2.1 (om'_mem H _ _) (om'_mem H _ _) hS _ _
  have hS'' : H.SendsTo (φ' : H.Wb t₁.f' →ₗ[E] H.Wb t₂.f') (H.Dl t₂.f' t₂.f (r + 1))
      (H.Dl t₁.f' t₁.f (r + 1)) (H.om' t₁.f' t₁.f) (H.om' t₂.f' t₂.f) := by
    rw [dl_swap_full H t₂.f t₂.f', dl_swap_full H t₁.f t₁.f', ← hermSp_om_eq_om'_swap H t₁.f t₁.f',
      ← hermSp_om_eq_om'_swap H t₂.f t₂.f']
    exact hS'
  have ho' : φ' (H.mkW t₁.f' ⟨_, omP_mem H t₁.f' t₁.f (unit_swap H t₁.f t₁.f' hg₁.2.2.2.1)⟩) =
      H.mkW t₂.f' ⟨_, omP_mem H t₂.f' t₂.f (unit_swap H t₂.f t₂.f' hg₂.2.2.2.1)⟩ :=
    map_mkW_inverse_smul_of_sendsTo H φ' (unit_swap H _ _ hg₁.2.2.2.1) (unit_swap H _ _ hg₂.2.2.2.1)
      (om'_mem H _ _) (om'_mem H _ _) hS'' _ _
  have hPc : ∀ w, PcL H hg₂ (φ w) = PcL H hg₁ w := fun w =>
    coordW_comp H φ hiso _ _ _ _ _ _ _ _ hz ho w
  have hPc' : ∀ w, PcL' H hg₂ (φ' w) = PcL' H hg₁ w := fun w =>
    coordW_comp H φ' hiso' _ _ _ _ _ _ _ _ ho' hz' w
  have hmem : ∀ θ : DDt H t₁ ≃ₗ[M.L.O] DDt H t₂, θ ∈ Theta H t₁ t₂ φ φ' ↔
      ((Psi H hg₁).symm.trans θ).trans (Psi H hg₂) ∈
        ThetaC M.L.O (M.L.cj : E →+* E) (H.Zhat t₁.f t₁.f') (H.Zhat f₂ f₂')
          (algebraMap F E t₁.T) (algebraMap F E t₁.T') := by
    intro θ
    have g1 := graph_transport (Psi H hg₁).toEquiv (Psi H hg₂).toEquiv θ.toEquiv φ
      (PcL H hg₁) (PcL H hg₂) (Gam H t₁) (Gam H t₂) _ _ (gam_image H hg₁) (gam_image H hg₂) hPc
      (gam_sep H hg₁ hg₂ rfl φ hz ho)
    have g2 := graph_transport (Psi H hg₁).toEquiv (Psi H hg₂).toEquiv θ.toEquiv φ'
      (PcL' H hg₁) (PcL' H hg₂) (Gam' H t₁) (Gam' H t₂) _ _ (gam_image' H hg₁) (gam_image' H hg₂)
      hPc' (gam_sep' H hg₁ hg₂ rfl φ' hz' ho')
    simp only [Theta, ThetaC, Set.mem_setOf_eq]
    constructor
    · rintro ⟨-, -, hI, hG, -⟩
      obtain ⟨a, b⟩ := hG hsplit
      exact ⟨(isomD_iff H hg₁ hg₂ θ).1 hI, g1.1 a, g2.1 b⟩
    · rintro ⟨hI, a, b⟩
      refine ⟨hD₂, hmm, (isomD_iff H hg₁ hg₂ θ).2 hI, fun _ => ⟨g1.2 a, g2.2 b⟩, ?_⟩
      intro g hg
      rw [hsplit] at hg
      cases hg
  let e : (DDt H t₁ ≃ₗ[M.L.O] DDt H t₂) ≃
      (DDc M.L.O (M.L.cj : E →+* E) (H.Zhat t₁.f t₁.f') (algebraMap F E t₁.T) (algebraMap F E t₁.T')
        ≃ₗ[M.L.O] DDc M.L.O (M.L.cj : E →+* E) (H.Zhat f₂ f₂') (algebraMap F E t₁.T)
          (algebraMap F E t₁.T')) :=
    { toFun := fun θ => ((Psi H hg₁).symm.trans θ).trans (Psi H hg₂)
      invFun := fun θc => ((Psi H hg₁).trans θc).trans (Psi H hg₂).symm
      left_inv := fun θ => by
        ext x
        simp
      right_inv := fun θc => by
        ext x
        simp }
  exact Nat.card_congr (e.subtypeEquiv hmem)
end Formalism.L2.SG.LocalCountModules.LocCntCommon
