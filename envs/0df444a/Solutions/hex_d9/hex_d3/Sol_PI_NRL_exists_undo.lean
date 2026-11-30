-- Prove2me | solution 1 for PI.NRL.exists_undo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:52:56.329901+00:00
-- url     : https://prove2.me/submissions/8d7cf344-61f3-487a-b505-ebbe56296207

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
import Definitions.hex_91.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_FrameActOneAdd
import Theorems.hex_00.hex_58.Thm_PI_NRL_NLam_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_23.hex_45.Thm_PI_NRL_actsBy_mul
import Theorems.hex_5f.hex_fc.Thm_PI_NRL_actsBy_one
import Theorems.hex_d7.hex_c8.Thm_PI_NRL_gmap_eq_iff
import Theorems.hex_53.hex_2c.Thm_PI_NRL_herm_eq
import Theorems.hex_57.hex_29.Thm_PI_NRL_row_elim
import Theorems.hex_f3.hex_32.Thm_PI_NRL_tv_actsBy
import Theorems.hex_8d.hex_8b.Thm_PI_NRL_tv_mem_NLam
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
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace PI.NRL
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (hint : IntLat Λ) (F : LFlag S r T) (g : 𝓞 E)
    (hrow : ∀ (a : Fin r) (t : Fin (r + 1) → 𝓞 E), ∃ v ∈ Λ, ∃ l : 𝓞 E,
      (l : E) + star (l : E) = -S.hT v v ∧ (∀ i, i ≤ a → S.hT v (F.fl.e i) = 0) ∧
      ∀ c, Fin.castSucc a < c → ∃ q : 𝓞 E, S.hT v (frame F c) = ((t c + g * q : 𝓞 E) : E))
    (hfe : ∀ a, F.fl.e a ∈ Λ)
    (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)) (hξ : UniUp ξ) :
    ∃ n ∈ NLam Λ F, ∃ M, ActsBy n (frame F) M ∧ ∃ Q, M * ξ = 1 + g • Q := by
  have hone : (1 : S.V ≃ₗ[E] S.V) ∈ NLam Λ F := by
    simp only [NLam, IsAutLam, Set.mem_setOf_eq]
    refine ⟨⟨Subgroup.one_mem _, ?_⟩, fun j x _ => ?_, fun x _ => ?_⟩
    · rw [gmap_eq_iff]
      exact ⟨fun y hy => hy, fun y hy => ⟨y, hy, rfl⟩⟩
    · show x - x ∈ _
      rw [sub_self]
      exact Submodule.zero_mem _
    · show x - x ∈ _
      rw [sub_self]
      exact Submodule.zero_mem _
  have hrow' : ∀ a : Fin (r + 1), a.val < r → ∀ t : Fin (r + 1) → 𝓞 E, ∃ w : Fin (r + 1) → 𝓞 E,
      (∀ c, c ≤ a → w c = 0) ∧ (∀ c, a < c → ∃ q, w c = t c + g * q) ∧
      (∃ n ∈ NLam Λ F, ActsBy n (frame F) (1 + rowMat a w)) := by
    intro a ha t
    obtain ⟨v, hv, l, hl, hperp, hcong⟩ := hrow ⟨a.val, ha⟩ t
    have hca : Fin.castSucc (⟨a.val, ha⟩ : Fin r) = a := Fin.ext rfl
    rw [hca] at hcong
    choose q hq using hcong
    let w : Fin (r + 1) → 𝓞 E := fun c => if h : a < c then t c + g * q c h else 0
    have hee : S.hT (F.fl.e ⟨a.val, ha⟩) (F.fl.e ⟨a.val, ha⟩) = 0 := F.fl.e_iso _ _
    have hve : S.hT v (F.fl.e ⟨a.val, ha⟩) = 0 := hperp _ le_rfl
    have hev : S.hT (F.fl.e ⟨a.val, ha⟩) v = 0 := by rw [herm_eq, hve, star_zero]
    have hw : ∀ c, S.hT v (frame F c) = (w c : E) := by
      intro c
      by_cases hc : a < c
      · simp only [w, dif_pos hc]
        exact hq c hc
      · simp only [w, dif_neg hc]
        have hcr : c.val < r := by
          have h' : ¬ a.val < c.val := fun h => hc (Fin.lt_def.mpr h)
          omega
        obtain ⟨c', rfl⟩ : ∃ c' : Fin r, Fin.castSucc c' = c := ⟨⟨c.val, hcr⟩, Fin.ext rfl⟩
        have hfc : frame F (Fin.castSucc c') = F.fl.e c' := by
          show Fin.snoc (α := fun _ => S.V) F.fl.e F.fl.z (Fin.castSucc c') = F.fl.e c'
          exact Fin.snoc_castSucc ..
        have hle : c' ≤ (⟨a.val, ha⟩ : Fin r) := by
          have h' : ¬ a.val < c'.val := fun h => hc (Fin.lt_def.mpr (by simpa using h))
          exact Fin.le_def.mpr (by simp only; omega)
        rw [hfc, hperp c' hle]
        simp
    refine ⟨w, fun c hc => ?_, fun c hc => ⟨q c hc, by simp only [w, dif_pos hc]⟩, ?_⟩
    · have hnc : ¬ a < c := not_lt.mpr hc
      simp only [w, dif_neg hnc]
    · refine ⟨tvEquiv (F.fl.e ⟨a.val, ha⟩) v (l : E) hee hev hve,
        tv_mem_NLam Λ hint F ⟨a.val, ha⟩ (hfe _) v hv hperp l hl hee hev hve, ?_⟩
      have hact := tv_actsBy F ⟨a.val, ha⟩ v (l : E) hee hev hve w hw
      rw [hca] at hact
      exact hact
  obtain ⟨M, ⟨n, hn, hact⟩, Q, hQ⟩ := row_elim g (fun M => ∃ n ∈ NLam Λ F, ActsBy n (frame F) M)
    ⟨1, hone, actsBy_one _⟩
    (fun M N hM hN => by
      obtain ⟨n₁, h₁, a₁⟩ := hM
      obtain ⟨n₂, h₂, a₂⟩ := hN
      exact ⟨n₁ * n₂, NLam_mul Λ F h₁ h₂, actsBy_mul a₁ a₂⟩)
    hrow' ξ hξ
  exact ⟨n, hn, M, hact, Q, hQ⟩
end PI.NRL
