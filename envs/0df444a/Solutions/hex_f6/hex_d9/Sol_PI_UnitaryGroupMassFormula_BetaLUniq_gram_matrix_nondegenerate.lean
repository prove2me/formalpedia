-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.gram_matrix_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:21.504819+00:00
-- url     : https://prove2.me/submissions/7e519bf0-fc3e-490e-9077-9dd32f0065ae

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Theorems.hex_23.hex_86.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_castSucc
import Theorems.hex_a3.hex_a5.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_last
import Theorems.hex_46.hex_07.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_coeffs_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_43.hex_6d.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_Xsp_le_UUE__257d80014878
import Theorems.hex_6c.hex_ab.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_Xsp_le_UUE
import Theorems.hex_6a.hex_62.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_mem_orth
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open GN
namespace PI.UnitaryGroupMassFormula.BetaLUniq
theorem _root_.solution : GramNondeg := by
  intro E _ _ _ S Λ r T T' F F' hΛ hL hL' hG
  let v : Fin (r + 1) ⊕ Fin (r + 1) → S.V := Sum.elim F.fl.fvec F'.fl.fvec
  have hsp : UUE Λ F F' = Submodule.span E (Set.range v) := by
    have hX : ∀ {T₀ : E} (F₀ : LFlag S r T₀), (∀ a, v (Sum.inl a) = F₀.fl.fvec a) ∨
        (∀ b, v (Sum.inr b) = F₀.fl.fvec b) → Xsp F₀ ≤ Submodule.span E (Set.range v) := by
      intro T₀ F₀ h
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      rcases h with h | h
      · exact ⟨Sum.inl i.castSucc, by rw [h, fvec_castSucc]⟩
      · exact ⟨Sum.inr i.castSucc, by rw [h, fvec_castSucc]⟩
    apply le_antisymm
    · unfold UUE spanE
      rw [Submodule.span_le]
      have hU : UU Λ F F' ≤ (Submodule.span E (Set.range v)).restrictScalars (𝓞 E) := by
        unfold UU
        refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
        · intro y hy
          exact hX F (Or.inl fun _ => rfl) hy.2
        · rw [Submodule.span_le, hL.2]
          rintro _ rfl
          exact Submodule.subset_span ⟨Sum.inl (Fin.last r), by simp [v, fvec_last]⟩
        · intro y hy
          exact hX F' (Or.inr fun _ => rfl) hy.2
        · rw [Submodule.span_le, hL'.2]
          rintro _ rfl
          exact Submodule.subset_span ⟨Sum.inr (Fin.last r), by simp [v, fvec_last]⟩
      exact hU
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rcases i with a | b
      · refine Fin.lastCases ?_ (fun i => ?_) a
        · show F.fl.fvec (Fin.last r) ∈ UUE Λ F F'
          rw [fvec_last, ← hL.2]
          apply Submodule.subset_span
          unfold UU
          exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
            (Submodule.mem_span_singleton_self _)))
        · show F.fl.fvec i.castSucc ∈ UUE Λ F F'
          rw [fvec_castSucc]
          exact Xsp_le_UUE S Λ hΛ F F' (Submodule.subset_span ⟨i, rfl⟩)
      · refine Fin.lastCases ?_ (fun i => ?_) b
        · show F'.fl.fvec (Fin.last r) ∈ UUE Λ F F'
          rw [fvec_last, ← hL'.2]
          apply Submodule.subset_span
          unfold UU
          exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
        · show F'.fl.fvec i.castSucc ∈ UUE Λ F F'
          rw [fvec_castSucc]
          exact Xsp_le_UUE' S Λ hΛ F F' (Submodule.subset_span ⟨i, rfl⟩)
  have hcoef : ∀ g : Fin (r + 1) ⊕ Fin (r + 1) → E,
      (∀ a, S.hT (F.fl.fvec a) (∑ i, g i • v i) = 0) →
      (∀ b, S.hT (F'.fl.fvec b) (∑ i, g i • v i) = 0) → g = 0 := by
    intro g h1 h2
    have hw : ∑ i, g i • v i =
        ∑ a, g (Sum.inl a) • F.fl.fvec a + ∑ b, g (Sum.inr b) • F'.fl.fvec b := by
      simp [v, Fintype.sum_sum_type]
    obtain ⟨hc, hc'⟩ := coeffs_zero F.fl F'.fl _ _ _ hw h1 h2 hG
    funext i
    rcases i with a | b
    · exact congrFun hc a
    · exact congrFun hc' b
  have hli : LinearIndependent E v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have := hcoef g (by simp [hg]) (by simp [hg])
    intro i
    simp [this]
  constructor
  · rw [hsp, finrank_span_eq_card hli]
    simp
    ring
  · rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_inf, hsp] at hw
    obtain ⟨hw1, hw2⟩ := hw
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hw1
    rw [mem_orth] at hw2
    have hg := hcoef g (fun a => hw2 _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩))
      (fun b => hw2 _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩))
    simp [hg]
end PI.UnitaryGroupMassFormula.BetaLUniq
