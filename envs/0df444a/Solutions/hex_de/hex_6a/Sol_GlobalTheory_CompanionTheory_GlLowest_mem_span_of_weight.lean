-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GlLowest.mem_span_of_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:18:09.473221+00:00
-- url     : https://prove2.me/submissions/14b46002-51ef-4ff8-a66c-ec6f4ef1dcb9

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_85.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeAlgebraFacts
import Theorems.hex_14.hex_88.Thm_GlobalTheory_CompanionTheory_GlLowest_diag_word
import Theorems.hex_01.hex_63.Thm_GlobalTheory_CompanionTheory_GlLowest_eig_mem
import Theorems.hex_43.hex_1f.Thm_GlobalTheory_CompanionTheory_GlLowest_diag_commute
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
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlLowest
open PositivityTheory.RgDs PositivityTheory.RgDs.K ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
  {L : Fin n → Fin n → Module.End ℂ M} {Φ : M}
namespace GlobalTheory.CompanionTheory.GlLowest
theorem _root_.solution (hL : IsGlRep L) {μ η : Fin n → ℝ} (hd : ∀ a, L a a Φ = (μ a : ℂ) • Φ)
    {x : M} (hx : x ∈ raiseSpan L Φ) (hη : ∀ c, L c c x = (η c : ℂ) • x) :
    x ∈ Submodule.span ℂ {y | ∃ r, IsRaising r ∧ μ + wt r = η ∧ y = lword L r Φ} := by
  classical
  set S₁ : Set M := {y | ∃ r, IsRaising r ∧ μ + wt r = η ∧ y = lword L r Φ} with hS₁
  set S₂ : Set M := {y | ∃ r, IsRaising r ∧ μ + wt r ≠ η ∧ y = lword L r Φ} with hS₂
  let Wt : (Fin n → ℂ) → Submodule ℂ M := fun χ => ⨅ i, (L i i).maxGenEigenspace (χ i)
  have hind : iSupIndep Wt :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun i => L i i)
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (diag_commute hL j i) φ)
  let χη : Fin n → ℂ := fun c => (η c : ℂ)
  have hmemW : ∀ (χ : Fin n → ℂ) (v : M), (∀ c, L c c v = χ c • v) → v ∈ Wt χ := by
    intro χ v hv
    exact Submodule.mem_iInf _ |>.2 fun i => eig_mem _ _ _ (hv i)
  have hsup : raiseSpan L Φ ≤ Submodule.span ℂ S₁ ⊔ Submodule.span ℂ S₂ := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨r, hr, rfl⟩
    by_cases h : μ + wt r = η
    · exact (le_sup_left : Submodule.span ℂ S₁ ≤ _) (Submodule.subset_span ⟨r, hr, h, rfl⟩)
    · exact (le_sup_right : Submodule.span ℂ S₂ ≤ _) (Submodule.subset_span ⟨r, hr, h, rfl⟩)
  have h1 : Submodule.span ℂ S₁ ≤ Wt χη := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨r, hr, he, rfl⟩
    refine hmemW _ _ fun c => ?_
    rw [diag_word hL hd r hr c, he]
  have h2 : Submodule.span ℂ S₂ ≤ ⨆ (χ) (_ : χ ≠ χη), Wt χ := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨r, hr, he, rfl⟩
    have hne : (fun c => (((μ + wt r) c : ℝ) : ℂ)) ≠ χη := by
      intro h
      apply he
      funext c
      exact Complex.ofReal_injective (congrFun h c)
    have hm := hmemW _ _ (diag_word hL hd r hr)
    exact (le_iSup₂ (f := fun (χ : Fin n → ℂ) (_ : χ ≠ χη) => Wt χ) _ hne) hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hsup hx)
  have hxW : a + b ∈ Wt χη := hmemW _ _ hη
  have hbW : b ∈ Wt χη := by
    have := Submodule.sub_mem _ hxW (h1 ha)
    simpa using this
  have hb0 : b = 0 := Submodule.disjoint_def.1 (hind χη) b hbW (h2 hb)
  rw [hb0, add_zero]
  exact ha
end GlobalTheory.CompanionTheory.GlLowest
