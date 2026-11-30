-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.exists_hwv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:43:16.203718+00:00
-- url     : https://prove2.me/submissions/f782bf74-e6c1-4549-a49e-a4852c130442

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_56.hex_29.Thm_Formalism_MainNotions_G_Joints_E_weight
import Theorems.hex_9f.hex_32.Thm_Formalism_MainNotions_G_Joints_htW_root_lt
import Theorems.hex_49.hex_e6.Thm_Formalism_MainNotions_G_Joints_weightSp_indep
import Theorems.hex_9d.hex_47.Thm_Formalism_MainNotions_G_Joints_stab_wt_decomp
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
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (E : GLOps n K V) [CharZero K] (h : GLRel E) (hwt : (⨆ mu : Fin n → ℤ, weightSp E mu) = ⊤)
    (W : Submodule K V) [FiniteDimensional K W] (hW : Stab E W) (hne : W ≠ ⊥) :
    ∃ mu, ∃ v ∈ W, IsHWV E mu v := by
  classical
  have hnon : Nonempty {mu : Fin n → ℤ | W ⊓ weightSp E mu ≠ ⊥} := by
    obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨T, f, hf, hsum⟩ := stab_wt_decomp E hwt W (fun a y hy => hW a a y hy) x hxW
    have : ∃ mu ∈ T, f mu ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx0 (hsum.trans (Finset.sum_eq_zero hall))
    obtain ⟨mu, hmu, hfm⟩ := this
    refine ⟨⟨mu, fun hb => hfm ?_⟩⟩
    have h1 : f mu ∈ W ⊓ weightSp E mu := ⟨(hf mu hmu).2, (hf mu hmu).1⟩
    rw [hb] at h1
    exact (Submodule.mem_bot K).1 h1
  have hex : ∀ mu : {mu : Fin n → ℤ | W ⊓ weightSp E mu ≠ ⊥}, ∃ v ∈ W ⊓ weightSp E mu.1, v ≠ 0 :=
    fun mu => Submodule.exists_mem_ne_zero_of_ne_bot mu.2
  choose v hv hv0 using hex
  have hli : LinearIndependent K v :=
    ((weightSp_indep E).comp Subtype.val_injective).linearIndependent _ (fun i => (hv i).2) hv0
  have hli' : LinearIndependent K (fun i => (⟨v i, (hv i).1⟩ : W)) :=
    LinearIndependent.of_comp W.subtype hli
  have hfin : Finite {mu : Fin n → ℤ | W ⊓ weightSp E mu ≠ ⊥} := hli'.finite
  obtain ⟨mu0, hmax⟩ := Finite.exists_max (fun mu : {mu : Fin n → ℤ | W ⊓ weightSp E mu ≠ ⊥} => htW mu.1)
  refine ⟨mu0.1, v mu0, (hv mu0).1, hv0 mu0, (hv mu0).2, fun a b hab => ?_⟩
  by_contra h0
  have hmem : (mu0.1 + rootW a b) ∈ {mu : Fin n → ℤ | W ⊓ weightSp E mu ≠ ⊥} := by
    intro hb
    have h1 : E a b (v mu0) ∈ W ⊓ weightSp E (mu0.1 + rootW a b) :=
      ⟨hW a b _ (hv mu0).1, E_weight E h a b mu0.1 _ (hv mu0).2⟩
    rw [hb] at h1
    exact h0 ((Submodule.mem_bot K).1 h1)
  have h2 := hmax ⟨_, hmem⟩
  have h3 := htW_root_lt mu0.1 a b hab
  simp only at h2
  omega
end Formalism.MainNotions.G.Joints
