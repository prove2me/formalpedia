-- Prove2me | solution 1 for GlobalTheory.GenericOrder.card_BQ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:43:53.846366+00:00
-- url     : https://prove2.me/submissions/03b71dfa-bdca-413d-a349-5bc07b52b3bf

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
import Theorems.hex_a1.hex_13.Thm_GlobalTheory_GenericOrder_card_quot_le
import Theorems.hex_8f.hex_80.Thm_GlobalTheory_GenericOrder_frame_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.GenericOrder
namespace GlobalTheory.GenericOrder
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (T T' : E) (F : LFlag S r T) (F' : LFlag S r T'), g ≠ 0 → Submodule.IsLattice E Λ → IsLift Λ F → IsLift Λ F' → (∀ b, frame F b ∈ Λ) → (∀ b, frame F' b ∈ Λ) → IsGeneric Λ g F F' → (Nat.card (BQ Λ F F') : ℝ) ≤ NE (E := E) g ^ (r + 1) := by
  intro E _ _ _ S r Λ g T T' F F' hg _ hL hL' hF hF' hG
  obtain ⟨ξ, -, hξ⟩ := hG
  have hcard : Nat.card (𝓞 E ⧸ Ideal.span {(g : 𝓞 E)}) = g ^ finrank ℚ E := by
    rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast, Ideal.absNorm_apply,
      Submodule.cardQuot_apply]
  haveI : Finite (𝓞 E ⧸ Ideal.span {(g : 𝓞 E)}) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hU1 : XLam Λ F ⊔ Submodule.span (𝓞 E) {F.zt} ≤ UU Λ F F' :=
    le_sup_left.trans le_sup_left
  have hU2 : XLam Λ F' ⊔ Submodule.span (𝓞 E) {F'.zt} ≤ UU Λ F F' :=
    sup_le (le_sup_right.trans le_sup_left) le_sup_right
  have hsm : ∀ (o : 𝓞 E) (x : S.V), (o : E) • x = o • x := fun o x => algebraMap_smul E o x
  have main := card_quot_le (RingOfIntegers.not_isField E) (g : 𝓞 E) (BLat Λ F F') (UU Λ F F')
    (Mplus Λ g F F' ξ) (fun b => ((g : E)⁻¹) • (frame F' b - frameAct (frame F) ξ b))
    (by
      intro b
      have hg' : (g : E) ≠ 0 := Nat.cast_ne_zero.2 hg
      have e : ((g : 𝓞 E) : E) = (g : E) := by simp
      rw [← hsm, e, smul_smul, mul_inv_cancel₀ hg', one_smul]
      refine Submodule.sub_mem _ (hU2 (frame_mem Λ F' hL' hF' b)) (Submodule.sum_mem _ fun a _ => ?_)
      rw [hsm]
      exact Submodule.smul_mem _ _ (hU1 (frame_mem Λ F hL hF a)))
    (fun b => Submodule.subset_span (Or.inr ⟨b, rfl⟩))
    (by
      refine Submodule.span_le.2 ?_
      rintro x ((hx | hx) | hx)
      · exact Submodule.mem_sup_left (hU1 (Submodule.mem_sup_left hx))
      · exact Submodule.mem_sup_left (hU1 (Submodule.mem_sup_right (Submodule.subset_span hx)))
      · exact Submodule.mem_sup_right (Submodule.subset_span hx))
    hξ
  rw [hcard] at main
  unfold NE
  exact_mod_cast main
end GlobalTheory.GenericOrder
