-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.pstep_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:06:39.665052+00:00
-- url     : https://prove2.me/submissions/c0256349-1fb8-43fc-8ace-e8531a5803f0

import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemZeroSubCoe
import Theorems.hex_da.hex_6c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_kerSub_le
import Theorems.hex_79.hex_8e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_mem_kerSub_coe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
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
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Module Formalism.MainNotions.RamifiedCoefficientChains.S9
variable {O : Type} [CommRing O] {FF : Type} [AddCommGroup FF] [Module O FF]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (A : Submodule O FF) {M : Type} [AddCommGroup M] [Module O M]
    (w : ↥A →ₗ[O] M) (X : Submodule O M) (s : Finset M) {lenO : ℕ∞} {m : ℕ} {c : ℝ}
    (hs : s.card ≤ m) (hw : ∀ a, w a ∈ X ⊔ Submodule.span O (s : Set M)) :
    PStep lenO m c A (kerSub A w X) True := by
  classical
  set Y := X ⊔ Submodule.span O (s : Set M) with hY
  set Xc : Submodule O ↥Y := X.comap Y.subtype
  refine ⟨kerSub_le A w X, ↥Y ⧸ Xc, inferInstance, inferInstance,
    Xc.mkQ.comp (w.codRestrict Y hw), fun x => ?_, fun _ => ?_, fun h => (h trivial).elim⟩
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      mem_kerSub_coe]
    simp [Xc]
  · let ψ : ↥(Submodule.span O (s : Set M)) →ₗ[O] ↥Y ⧸ Xc :=
      Xc.mkQ.comp (Submodule.inclusion (le_sup_right : Submodule.span O (s : Set M) ≤ Y))
    let g : M → ↥Y ⧸ Xc := fun x =>
      if h : x ∈ Submodule.span O (s : Set M) then ψ ⟨x, h⟩ else 0
    refine ⟨s.image g, Finset.card_image_le.trans hs, ?_⟩
    have hrange : LinearMap.range ψ = ⊤ := by
      rw [eq_top_iff]
      rintro q -
      obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective Xc q
      obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
      refine ⟨⟨z, hz⟩, ?_⟩
      simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq]
      simp only [Xc, Submodule.mem_comap, Submodule.subtype_apply]
      have : ((Submodule.inclusion (le_sup_right : Submodule.span O (s : Set M) ≤ Y) ⟨z, hz⟩ -
          ⟨x + z, hy⟩ : ↥Y) : M) = -x := by
        simp
      rw [this]
      exact X.neg_mem hx
    rw [eq_top_iff, ← hrange, LinearMap.range_eq_map, ← Submodule.span_span_coe_preimage,
      Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨⟨x, hxs⟩, hx, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, ?_⟩)
    simp [g, hxs]
end Formalism.MainNotions.N.Pv.LocalLengthBound
