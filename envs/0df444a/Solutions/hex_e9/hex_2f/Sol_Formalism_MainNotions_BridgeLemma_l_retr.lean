-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.l_retr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:53:28.929631+00:00
-- url     : https://prove2.me/submissions/dd5e68a8-7264-43ad-8c46-9b316176750b

import Definitions.hex_ee.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLiftDef
import Definitions.hex_5c.hex_ba.Def_Lemmata_GeneralBFactRightAltForm_Imports
import Definitions.hex_31.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LretrCancel
import Theorems.hex_51.hex_d4.Thm_Formalism_MainNotions_BridgeLemma_lretr_den
import Theorems.hex_42.hex_6a.Thm_Formalism_MainNotions_BridgeLemma_lretr_cancel
import Theorems.hex_92.hex_97.Thm_Formalism_MainNotions_BridgeLemma_lretr_mem
import Theorems.hex_d2.hex_ef.Thm_Formalism_MainNotions_BridgeLemma_lretr_rho
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat NumberField Module
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution : IntegralRetraction := by
  intro E _ _ _ S Λ X hΛ
  obtain ⟨ρ, hρX, hρid⟩ := lretr_rho Λ hΛ.fg X
  obtain ⟨b, hbΛ, hbs, hbi⟩ := exists_linearIndependent E (Λ : Set S.V)
  have hspan : Submodule.span E b = ⊤ := by rw [hbs]; exact hΛ.span_eq_top
  let B : Basis b E S.V := Basis.mk hbi (by rw [Subtype.range_coe]; exact hspan.ge)
  have hB : ∀ i : b, B i = (i : S.V) := fun i => by simp [B]
  let P : S.V →ₗ[E] S.V := B.constr E (fun i : b => ((ρ ⟨i, hbΛ i.2⟩ : Λ) : S.V))
  have hPb : ∀ i : b, P (i : S.V) = ((ρ ⟨i, hbΛ i.2⟩ : Λ) : S.V) := fun i => by
    have h := B.constr_basis E (fun i : b => ((ρ ⟨i, hbΛ i.2⟩ : Λ) : S.V)) i
    rw [hB i] at h
    exact h
  have hPsm : ∀ (d : 𝓞 E) (y : S.V), P (d • y) = d • P y := fun d y => by
    rw [← algebraMap_smul E d, map_smul, algebraMap_smul]

  have hPspan : ∀ y (hy : y ∈ Submodule.span (𝓞 E) b) (hyΛ : y ∈ Λ), P y = ((ρ ⟨y, hyΛ⟩ : Λ) : S.V) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => intro hyΛ; exact hPb ⟨x, hx⟩
    | zero =>
      intro hyΛ
      have : (⟨0, hyΛ⟩ : Λ) = 0 := rfl
      rw [this, map_zero, map_zero]; rfl
    | add x y hx hy ihx ihy =>
      intro hyΛ
      have hxΛ : x ∈ Λ := Submodule.span_le.2 hbΛ hx
      have hyΛ' : y ∈ Λ := Submodule.span_le.2 hbΛ hy
      have : (⟨x + y, hyΛ⟩ : Λ) = ⟨x, hxΛ⟩ + ⟨y, hyΛ'⟩ := rfl
      rw [this, map_add, map_add, ihx hxΛ, ihy hyΛ']; rfl
    | smul c x hx ihx =>
      intro hyΛ
      have hxΛ : x ∈ Λ := Submodule.span_le.2 hbΛ hx
      have : (⟨c • x, hyΛ⟩ : Λ) = c • ⟨x, hxΛ⟩ := rfl
      rw [hPsm, this, map_smul, ihx hxΛ]; rfl
  have hPΛ : ∀ y (hyΛ : y ∈ Λ), P y = ((ρ ⟨y, hyΛ⟩ : Λ) : S.V) := by
    intro y hyΛ
    obtain ⟨d, hd, hdy⟩ := lretr_den (b : Set S.V) y (by rw [hspan]; trivial)
    apply lretr_cancel d hd
    rw [← hPsm, hPspan _ hdy (Λ.smul_mem d hyΛ)]
    have : (⟨d • y, Λ.smul_mem d hyΛ⟩ : Λ) = d • ⟨y, hyΛ⟩ := rfl
    rw [this, map_smul]; rfl
  have hden : ∀ y : S.V, ∃ d : 𝓞 E, d ≠ 0 ∧ d • y ∈ Λ := by
    intro y
    obtain ⟨d, hd, hdy⟩ := lretr_den (b : Set S.V) y (by rw [hspan]; trivial)
    exact ⟨d, hd, Submodule.span_le.2 hbΛ hdy⟩
  refine ⟨P, fun x hx => ?_, fun y => ?_, fun l hl => ?_⟩
  · obtain ⟨d, hd, hdx⟩ := hden x
    apply lretr_cancel d hd
    rw [← hPsm, hPΛ _ hdx, hρid ⟨d • x, hdx⟩ (by
      show d • x ∈ X
      rw [← algebraMap_smul E d]; exact X.smul_mem _ hx)]
  · obtain ⟨d, hd, hdy⟩ := hden y
    apply lretr_mem X d hd
    rw [← hPsm, hPΛ _ hdy]
    exact hρX _
  · rw [hPΛ l hl]
    exact (ρ ⟨l, hl⟩).2
end Formalism.MainNotions.BridgeLemma
