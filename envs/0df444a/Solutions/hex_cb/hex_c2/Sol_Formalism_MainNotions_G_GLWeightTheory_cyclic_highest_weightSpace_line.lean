-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.cyclic_highest_weightSpace_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:12:45.535078+00:00
-- url     : https://prove2.me/submissions/535c1954-2549-4c8f-a494-d3aee002bc6e

import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Definitions.hex_25.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantKillsCyclicOfZero
import Theorems.hex_0a.hex_ad.Thm_Formalism_MainNotions_G_GLWeightTheory_lowering_monomial_raises_height
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5e.hex_6a.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_rep_shifts_weights
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_77.hex_ac.Thm_Formalism_MainNotions_G_GLWeightTheory_lowering_word_span_enveloping_stable
import Theorems.hex_7e.hex_ae.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSpace_iff_diag_eigen
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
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
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution [CharZero K] [FiniteDimensional K V] (E : GLOps n K V) (hE : IsGLRep E) (mu : Fin n → ℤ) (v : V)
    (hv : IsHWV E mu v) (x : V) (hx : x ∈ cyclicSubmodule E v) (hxw : x ∈ weightSp E mu) : ∃ c : K, x = c • v := by
  classical
  have hs : OperatorsShiftWeightsByRoots E := gl_rep_shifts_weights hE

  set Hh : Module.End K V := ∑ c : Fin n, (((c : ℕ) : ℤ) : K) • E c c with hHh
  have hH : ∀ nu (w : V), w ∈ weightSp E nu → Hh w = ((weightHeightRootWeights nu : ℤ) : K) • w := by
    intro nu w hw
    rw [mem_weightSpace_iff_diag_eigen] at hw
    rw [hHh, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, hw, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    simp [weightHeightRootWeights]

  have hvY : v ∈ loweringWordSpan E v := Submodule.subset_span ⟨1, (loweringWordMonoid E).one_mem, by simp⟩
  have hcY : cyclicSubmodule E v ≤ loweringWordSpan E v := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨u, hu, rfl⟩
    exact lowering_word_span_enveloping_stable hE hv hu v hvY
  set S : Submodule K V := Submodule.span K
    {y | ∃ nu, y ∈ weightSp E nu ∧ weightHeightRootWeights mu < weightHeightRootWeights nu} with hS
  have hYS : loweringWordSpan E v ≤ K ∙ v ⊔ S := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨u, hu, rfl⟩
    obtain ⟨nu, hnu, hc⟩ := lowering_monomial_raises_height hs hv.2.1 hu
    rcases hc with ⟨he, -⟩ | hlt
    · rw [he]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨nu, hnu, hlt⟩)
  obtain ⟨y, hy, s, hsS, hys⟩ := Submodule.mem_sup.1 (hYS (hcY hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  refine ⟨c, ?_⟩
  have hsx : s = x - c • v := by rw [← hys]; abel
  have hs1 : s ∈ Hh.eigenspace ((weightHeightRootWeights mu : ℤ) : K) := by
    rw [Module.End.mem_eigenspace_iff, hsx, map_sub, map_smul, hH mu x hxw, hH mu v hv.2.1, smul_sub,
      smul_comm]
  have hs2 : s ∈ ⨆ (l : K) (_ : l ≠ ((weightHeightRootWeights mu : ℤ) : K)), Hh.eigenspace l := by
    refine (Submodule.span_le.2 ?_) hsS
    rintro w ⟨nu, hnu, hlt⟩
    have hne : ((weightHeightRootWeights nu : ℤ) : K) ≠ ((weightHeightRootWeights mu : ℤ) : K) := by
      exact_mod_cast hlt.ne'
    refine Submodule.mem_iSup_of_mem ((weightHeightRootWeights nu : ℤ) : K) (Submodule.mem_iSup_of_mem hne ?_)
    rw [Module.End.mem_eigenspace_iff]
    exact hH nu w hnu
  have h0 : s = 0 :=
    (Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep Hh ((weightHeightRootWeights mu : ℤ) : K))) s hs1 hs2
  rw [← hys, h0, add_zero]
end Formalism.MainNotions.G.GLWeightTheory
