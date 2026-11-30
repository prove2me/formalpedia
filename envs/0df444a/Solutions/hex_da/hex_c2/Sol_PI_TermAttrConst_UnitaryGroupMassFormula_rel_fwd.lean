-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.rel_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:00:06.865724+00:00
-- url     : https://prove2.me/submissions/c0f50897-3f39-47c9-b378-1e5e326a243c

import Mathlib
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Definitions.hex_65.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_SpanFrameLtSucc
import Theorems.hex_60.hex_2e.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_cg_apply
import Theorems.hex_58.hex_78.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_ell_transport
import Theorems.hex_32.hex_2b.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_lieN_transport
import Theorems.hex_15.hex_66.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_lieN_conj_nlam
import Theorems.hex_60.hex_0c.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_ell_conj_nlam
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_15.hex_48.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_Xflag_mem_transport
import Theorems.hex_f1.hex_0a.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_Xsp_mem_transport
import Theorems.hex_b3.hex_9e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_isom_app
import Theorems.hex_cd.hex_bf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_inv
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
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (K : Type) [Field K] [Algebra K E] (Λ : Submodule (𝓞 E) S.V) {F : LFlag S r T}
    {x y : LFlag S r T'} (h : DCRel Λ F x y) (hx : Relevant K F.fl x.fl) : Relevant K F.fl y.fl := by
  intro Y hY
  obtain ⟨hYF, hYy⟩ := hY
  obtain ⟨n, hn, m, hm, hfr, -⟩ := h
  let g : S.V ≃ₗ[E] S.V := m.trans n
  have hfr' : ∀ a, frame y a = g (frame x a) := fun a => hfr a
  have hgi : ∀ u v, S.hT (g.symm.symm u) (g.symm.symm v) = S.hT u v := by
    intro u v
    rw [LinearEquiv.symm_symm]
    show S.hT (n (m u)) (n (m v)) = S.hT u v
    rw [isom_app hn.1.1, isom_app hm.1.1]
  have hgs : ∀ u v, S.hT (g.symm u) (g.symm v) = S.hT u v := by
    intro u v
    have := hgi (g.symm u) (g.symm v)
    rw [LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
    exact this.symm
  have hni : n.symm ∈ NLam Λ F := nlam_inv hn
  have hY1F := lieN_conj_nlam Λ hni hYF
  have hY1e := ell_conj_nlam Λ hni hYF
  have hXa : ∀ a v, v ∈ x.fl.Xa a ↔ g.symm.symm v ∈ y.fl.Xa a := by
    intro a v
    rw [LinearEquiv.symm_symm]
    exact ⟨fun hv => (Xflag_mem_transport hfr' a (g v)).2 (by simpa using hv),
      fun hv => by simpa using (Xflag_mem_transport hfr' a (g v)).1 hv⟩
  have hX : ∀ v, v ∈ x.fl.X ↔ g.symm.symm v ∈ y.fl.X := by
    intro v
    rw [LinearEquiv.symm_symm]
    exact ⟨fun hv => (Xsp_mem_transport hfr' (g v)).2 (by simpa using hv),
      fun hv => by simpa using (Xsp_mem_transport hfr' (g v)).1 hv⟩
  have hY2 : cg g.symm Y ∈ x.fl.LieN := lieN_transport y.fl x.fl g.symm hgs hXa hX hYy
  have hY2e : x.fl.ell (cg g.symm Y) = y.fl.ell Y := by
    refine ell_transport y.fl x.fl g.symm (fun a => ?_) Y
    have := hfr' a
    simp only [frame] at this
    rw [this, LinearEquiv.symm_apply_apply]
  have hc : cg m (cg g.symm Y) = cg n.symm Y := by
    ext v
    simp only [cg_apply, LinearEquiv.symm_symm]
    show m (m.symm (n.symm (Y (n (m (m.symm v)))))) = n.symm (Y (n v))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hY1x : cg n.symm Y ∈ x.fl.LieN := hc ▸ lieN_conj_nlam Λ hm hY2
  have hY1xe : x.fl.ell (cg n.symm Y) = x.fl.ell (cg g.symm Y) := by
    rw [← hc]
    exact ell_conj_nlam Λ hm hY2
  have key := hx (cg n.symm Y) ⟨hY1F, hY1x⟩
  unfold FlagG.dpsi at key ⊢
  rw [← hY1e, key, hY1xe, hY2e]
end PI.TermAttrConst.UnitaryGroupMassFormula
