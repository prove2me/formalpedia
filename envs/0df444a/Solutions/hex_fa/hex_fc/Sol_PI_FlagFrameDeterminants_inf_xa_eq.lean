-- Prove2me | solution 1 for PI.FlagFrameDeterminants.inf_xa_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:48:30.167108+00:00
-- url     : https://prove2.me/submissions/24e3499a-0808-4fd6-929e-a45392dbac1c

import Mathlib
import Definitions.hex_48.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameA
import Definitions.hex_13.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameB
import Theorems.hex_06.hex_02.Thm_PI_FlagFrameDeterminants_mem_frameSpan
import Theorems.hex_ac.hex_b8.Thm_PI_FlagFrameDeterminants_mem_pseudoSpan_of
import Theorems.hex_8f.hex_9f.Thm_PI_FlagFrameDeterminants_partial_flag_le_total
import Theorems.hex_50.hex_e8.Thm_PI_FlagFrameDeterminants_e_mem_xa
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
noncomputable section
open NumberField
open PI PI.FlagFrameDeterminants
open Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.IsoDetDefs
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T : E}
namespace PI.FlagFrameDeterminants
theorem _root_.solution (F : FlagG S r T) (Λ : Submodule (𝓞 E) S.V)
    (𝔞 : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    (hX : Λ ⊓ toO S F.X = Submodule.span (𝓞 E) {y | ∃ (a : Fin r) (x : E), x ∈ 𝔞 a ∧ y = x • F.e a})
    {j : ℕ} (hj : j ≤ r) :
    Λ ⊓ toO S (F.Xa j) = pseudoSpan (fun a : Fin j => 𝔞 (Fin.castLE hj a)) (fun a => F.e (Fin.castLE hj a)) := by
  classical
  apply le_antisymm
  · intro v hv
    have hvX : v ∈ Λ ⊓ toO S F.X := ⟨hv.1, partial_flag_le_total F j hv.2⟩
    rw [hX] at hvX
    obtain ⟨c, hc, rfl⟩ := mem_frameSpan 𝔞 F.e hvX
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Fin.sum_univ_add] at hv ⊢
    have h1 : ∑ i : Fin j, c (Fin.castAdd k i) • F.e (Fin.castAdd k i) ∈ F.Xa j :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (e_mem_xa F _ (by simp))
    have h2 : ∑ i : Fin k, c (Fin.natAdd j i) • F.e (Fin.natAdd j i) ∈
        Submodule.span E (F.e '' {a | j ≤ a.val}) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, by simp, rfl⟩)
    have h3 : ∑ i : Fin k, c (Fin.natAdd j i) • F.e (Fin.natAdd j i) ∈ F.Xa j := by
      have := (F.Xa j).sub_mem hv.2 h1
      simpa using this
    have hdis := F.e_indep.disjoint_span_image (s := {a : Fin (j + k) | a.val < j}) (t := {a | j ≤ a.val})
      (Set.disjoint_left.mpr fun a ha hb => by simp at ha hb; omega)
    have h0 : ∑ i : Fin k, c (Fin.natAdd j i) • F.e (Fin.natAdd j i) = 0 :=
      (Submodule.disjoint_def.mp hdis) _ h3 h2
    rw [h0, add_zero]
    have := mem_pseudoSpan_of (fun a : Fin j => 𝔞 (Fin.castLE hj a)) (fun a => F.e (Fin.castLE hj a))
      (fun a => c (Fin.castLE hj a)) (fun a => hc _)
    convert this using 3 <;> rfl
  · refine iSup_le fun a => ?_
    rintro v ⟨x, hx, rfl⟩
    have hm : x • F.e (Fin.castLE hj a) ∈ Λ ⊓ toO S F.X := by
      rw [hX]; exact Submodule.subset_span ⟨_, x, hx, rfl⟩
    exact ⟨hm.1, Submodule.smul_mem _ _ (e_mem_xa F _ (by simp))⟩
end PI.FlagFrameDeterminants
