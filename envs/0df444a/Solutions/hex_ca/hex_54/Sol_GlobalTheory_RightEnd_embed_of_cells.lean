-- Prove2me | solution 1 for GlobalTheory.RightEnd.embed_of_cells
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:21:37.076055+00:00
-- url     : https://prove2.me/submissions/b7f9b888-c975-437e-9fe1-f3a216a76ed7

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
import Theorems.hex_55.hex_1f.Thm_GlobalTheory_RightEnd_chain_ends
import Theorems.hex_f1.hex_b0.Thm_GlobalTheory_RightEnd_step_killed
import Theorems.hex_ab.hex_d7.Thm_GlobalTheory_RightEnd_embed_of_equiv
import Theorems.hex_98.hex_b5.Thm_GlobalTheory_RightEnd_embed_step
import Theorems.hex_0b.hex_97.Thm_GlobalTheory_RightEnd_sigmaSingle_mk
import Theorems.hex_30.hex_da.Thm_GlobalTheory_RightEnd_diag_cell
import Theorems.hex_9f.hex_1a.Thm_GlobalTheory_RightEnd_other_cell
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_5c.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_cols
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_rows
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.RightEnd
theorem _root_.solution {m : Type}
    [Fintype m] [DecidableEq m] {W Y J : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup J] [Module ℂ J]
    [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ (GL m k) W) (ψ : GL (Fin 1) k →* ℂˣ)
    (ρ : Representation ℂ (Levi k (Two m (Fin 1))) J) (N : ℕ)
    (b : Fin N ≃ SizeMatrix (Two m (Fin 1)) (Two m (Fin 1))) (S : Fin (N + 1) → Subrepresentation ρ)
    (h0 : S 0 = ⊥) (hN : S (Fin.last N) = ⊤)
    (hS : ∀ (t : Fin N) (f : ∀ i, (Σ j, Fin ((b t).1 i j)) ≃ Two m (Fin 1) i)
      (g : ∀ j, (Σ i, Fin ((b t).1 i j)) ≃ Two m (Fin 1) j),
      Nonempty ((subQuot (S t.succ) (S t.castSucc)).Equiv
        (cellFunctor f g (lineRep (M := Two m (Fin 1)) τ ψ))))
    (s : Bool → kˣ) (hs₀ : s false = 1) (c : ℂ)
    (hq : ∀ (d : Bool → ℕ) (f : (Σ j, Fin (d j)) ≃ m), d true = 1 → ∃ q : ℂ[X], q.eval c ≠ 0 ∧
      aeval (jac f τ (scalars (fun j => Fin (d j)) s)) q = 0)
    (j : Y →ₗ[ℂ] J)
    (hj : Function.Injective j)
    (A : Representation ℂ (GL m k × GL (Fin 1) k) Y)
    (hA : ∀ g y, j (A g y) = ρ (leviTwo k m (Fin 1) g) (j y)) (z : GL m k × GL (Fin 1) k)
    (hzs : leviTwo k m (Fin 1) z = scalars (Two m (Fin 1)) s) (hAz : ∀ y, A z y = c • y) :
    ∃ F : Y →ₗ[ℂ] W, Function.Injective F ∧ ∀ g y,
      F (A g y) = lineRep (M := Two m (Fin 1)) τ ψ (leviTwo k m (Fin 1) g) (F y) := by
  have hz : ∀ y, ρ (scalars (Two m (Fin 1)) s) (j y) = c • j y := fun y => by
    rw [← hzs, ← hA, hAz, map_smul]
  have hc : ∀ i, Fintype.card (Two m (Fin 1) i) = cond i 1 (Fintype.card m) := by
    rintro (_ | _) <;> simp
  let b₀ : SizeMatrix (Two m (Fin 1)) (Two m (Fin 1)) :=
    ⟨fun i j => if i = j then Fintype.card (Two m (Fin 1) i) else 0,
      fun i => by simp, fun j => by simp⟩
  obtain ⟨t₀, ht₀⟩ := b.surjective b₀
  obtain ⟨⟨q₁, h₁, k₁⟩, q₂, h₂, k₂⟩ := chain_ends
    (ρ
      (scalars (Two m (Fin 1)) s)) c N (fun t => (S t).toSubmodule)
    (congrArg Subrepresentation.toSubmodule h0) (congrArg Subrepresentation.toSubmodule hN) t₀
    fun t ht => by
      have r0 := (b t).2.1 false
      have r1 := (b t).2.1 true
      have c0 := (b t).2.2 false
      have c1 := (b t).2.2 true
      simp only [Fintype.sum_bool, hc, cond] at r0 r1 c0 c1
      have h11 : (b t).1 true true = 0 := by
        by_contra hne
        refine ht (b.injective (Subtype.ext ?_))
        rw [ht₀]
        funext i j
        cases i <;> cases j <;> simp [b₀, hc] <;> omega
      have f := (b t).nonempty_rows.some
      have g := (b t).nonempty_cols.some
      have φ := (hS t f g).some
      refine (hq _ (f false) (by omega)).imp fun q ⟨hq1, hq2⟩ => ?_
      have h3 := other_cell (c := fun i j => Fin ((b t).1 i j)) f g
        ⟨fun x => by have := x.2; omega⟩ τ ψ s hs₀ q hq2
      exact ⟨hq1, step_killed _ _ φ _ q h3⟩
  obtain ⟨j', hj', hj''⟩ := embed_step (S t₀.succ) (S t₀.castSucc) _ c j hj hz q₁ q₂ h₁ h₂ k₁ k₂
  have he : ∀ i j, i ≠ j → IsEmpty (Fin ((b t₀).1 i j)) := fun i j h => by
    rw [ht₀]
    exact ⟨fun x => by have := x.2; simp [b₀, h] at this⟩
  let κ : ∀ i, Fin ((b t₀).1 i i) ≃ Two m (Fin 1) i := fun i =>
    Fintype.equivOfCardEq (by rw [ht₀]; simp [b₀])
  let f : ∀ i, (Σ j, Fin ((b t₀).1 i j)) ≃ Two m (Fin 1) i := fun i =>
    (sigmaSingle (X := fun j => Fin ((b t₀).1 i j)) i fun j h => he i j h.symm).trans (κ i)
  let g : ∀ j, (Σ i, Fin ((b t₀).1 i j)) ≃ Two m (Fin 1) j := fun j =>
    (sigmaSingle (X := fun i => Fin ((b t₀).1 i j)) j fun i h => he i j h).trans (κ j)
  obtain ⟨φ⟩ := hS t₀ f g
  obtain ⟨E, hE, hE'⟩ := embed_of_equiv φ (diag_cell (c := fun i j => Fin ((b t₀).1 i j)) f g he
    (fun i t => by simp only [f, g, Equiv.trans_apply, sigmaSingle_mk])
    (lineRep (M := Two m (Fin 1)) τ ψ))
  refine ⟨E ∘ₗ j', hE.comp hj', fun l y => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hj'' _ y _ (hA l y), hE']
end GlobalTheory.RightEnd
