-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.segment_sum_kappa_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:21:01.493717+00:00
-- url     : https://prove2.me/submissions/952424dc-c813-4adc-a339-90fab5ab74a6

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
import Theorems.hex_33.hex_a4.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_pi_marginal_injective
import Theorems.hex_b4.hex_27.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_pi_option_split
import Theorems.hex_76.hex_2d.Thm_Formalism_MainNotions_flipOneThree_Pf_segment_mean_kappa_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_81.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_sgTop_inj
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (K : Cst) (hK : K.Pos) (hA : K.admitted D) (X : Dat) (hF : MeanKappaNumericalFacts K X)
    (R : RS X.p X.n') (jj : Fin (numSeg X.TT)) (B : X.TT → ℕ) (hB : ∀ s, B s ∈ X.WbP K)
    (hc : 0 < (X.WaP K).card) :
    ∑ A ∈ Fintype.piFinset (fun _ : X.TT => X.WaP K),
        kapTI R.O K.C₀ K.CA K.CE1 K.CE2 K.Cm X.p X.n' X.m X.TT X.G' X.N₁ X.Y X.a X.b' X.c4 (ex A) (ex B) jj ≤
      ((X.WaP K).card : ℝ) ^ X.N * (K.CA * ((segS X.TT jj : ℝ) + 1) * X.N₁ / X.Y) := by
  have h1 := segment_mean_kappa_bound D K hK hA X hF R jj B hB
  have hcpos : (0 : ℝ) < ((X.WaP K).card : ℝ) := by exact_mod_cast hc
  rw [div_le_iff₀ (pow_pos hcpos _)] at h1
  have h2 : ∀ A : X.TT → ℕ,
      kapTI R.O K.C₀ K.CA K.CE1 K.CE2 K.Cm X.p X.n' X.m X.TT X.G' X.N₁ X.Y X.a X.b' X.c4 (ex A) (ex B) jj =
        (fun A' : Option (Fin (segS X.TT jj)) → ℕ => kapSeg K X R jj B (fun i => A' (some i)) (A' none))
          (A ∘ sgTop X.TT jj) := by
    intro A
    show kapSeg K X R jj B (segATop X.TT (ex A) jj) (segAPlus X.TT (ex A) jj) = _
    have e1 : segATop X.TT (ex A) jj = fun i => (A ∘ sgTop X.TT jj) (some i) := by
      funext i
      exact dif_pos (sg_pos_spec X.TT jj i).1
    have e2 : segAPlus X.TT (ex A) jj = (A ∘ sgTop X.TT jj) none := dif_pos (sg_next_mem X.TT jj).1
    rw [e1, e2]
  have h3 := sum_pi_marginal_injective (sgTop X.TT jj) (sgTop_inj X.TT jj) (X.WaP K)
    (fun A' : Option (Fin (segS X.TT jj)) → ℕ => kapSeg K X R jj B (fun i => A' (some i)) (A' none))
  have h4 := (Finset.sum_congr rfl (fun A (_ : A ∈ Fintype.piFinset (fun _ : X.TT => X.WaP K)) => h2 A)).trans h3
  rw [h4, sum_pi_option_split (X.WaP K) (kapSeg K X R jj B)]
  have hcard : Fintype.card (Option (Fin (segS X.TT jj))) = segS X.TT jj + 1 := by simp
  have hN : Fintype.card X.TT = X.N := Fintype.card_coe _
  have hle : segS X.TT jj + 1 ≤ X.N := by
    rw [← hcard, ← hN]
    exact Fintype.card_le_of_injective _ (sgTop_inj X.TT jj)
  rw [hcard, hN]
  calc ((X.WaP K).card : ℝ) ^ (X.N - (segS X.TT jj + 1)) *
        ∑ f ∈ Fintype.piFinset (fun _ : Fin (segS X.TT jj) => X.WaP K), ∑ x ∈ X.WaP K, kapSeg K X R jj B f x
      ≤ ((X.WaP K).card : ℝ) ^ (X.N - (segS X.TT jj + 1)) *
        (K.CA * ((segS X.TT jj : ℝ) + 1) * X.N₁ / X.Y * ((X.WaP K).card : ℝ) ^ (segS X.TT jj + 1)) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hcpos.le _)
    _ = ((X.WaP K).card : ℝ) ^ (X.N - (segS X.TT jj + 1) + (segS X.TT jj + 1)) *
        (K.CA * ((segS X.TT jj : ℝ) + 1) * X.N₁ / X.Y) := by
        rw [pow_add]
        ring
    _ = _ := by rw [Nat.sub_add_cancel hle]
end Formalism.MainNotions.flipOneThree.Pf
