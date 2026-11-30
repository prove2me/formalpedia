-- Prove2me | solution 1 for Formalism.MainNotions.G.PolBridge.mem_ycond_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:11:21.573853+00:00
-- url     : https://prove2.me/submissions/9d550eb3-1665-49a1-99ff-9c9a8295b2e4

import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Theorems.hex_3f.hex_f2.Thm_Formalism_MainNotions_G_PolBridge_chWt_eq
import Theorems.hex_7b.hex_44.Thm_Formalism_MainNotions_G_PolBridge_ycond_le
import Theorems.hex_92.hex_a0.Thm_Formalism_MainNotions_G_PolBridge_glAct_mem_gens
import Theorems.hex_b0.hex_6c.Thm_Formalism_MainNotions_G_PolBridge_polGen_le_ycond
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_48.hex_c9.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_stable_contains_components
import Theorems.hex_a3.hex_c4.Thm_Formalism_MainNotions_G_GLWeightTheory_generated_submodule_stable
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_78.hex_8b.Thm_Formalism_MainNotions_G_GLWeightTheory_scalarExtension_monomial_weights
import Theorems.hex_13.hex_d7.Thm_Formalism_MainNotions_G_GLWeightTheory_self_mem_generated_submodule
import Theorems.hex_ad.hex_6a.Thm_Formalism_MainNotions_G_GLWeightTheory_valuationsAdditive_D7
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.PolBridge
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.G.PolBridge
theorem _root_.solution (D : Formalism.BasicNotions.D7) (LL : ChainLetters N) (j : ℕ) (M : ℤ) (G : MvPolynomial (Fin N × Fin r) K) :
    G ∈ YCond K (r := r) LL j (M : WithTop ℤ) ↔
      lam1S (⟨LL.vec⟩ : Letters (Fin N)) {i : Fin N | (i : ℕ) < j} G ≤ (M : WithBot ℤ) := by
  classical
  have hV := (valuationsAdditive_D7 D K (Fin N) (⟨LL.vec⟩ : Letters (Fin N)) r {i : Fin N | (i : ℕ) < j}).2.2.2.2.2 G M
  rw [hV]
  constructor
  · intro hG mu hmu
    obtain ⟨x, hx, hx0, hxw⟩ := hmu
    have hxY := polGen_le_ycond LL j (M : WithTop ℤ) G hG hx
    have hxR := ycond_le (K := K) (r := r) LL j (M : WithTop ℤ) hxY
    rw [MvPolynomial.mem_restrictSupport_iff] at hxR
    have hne : x.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h; exact hx0 (MvPolynomial.support_eq_empty.1 h)
    obtain ⟨m, hm⟩ := hne
    have h1 := hxR hm
    simp only [Set.mem_setOf_eq] at h1
    rw [← hxw m hm, ← chWt_eq]
    exact_mod_cast h1
  · intro hw
    set W := polGenSub K (⟨LL.vec⟩ : Letters (Fin N)) {i : Fin N | (i : ℕ) < j} G with hWdef
    have hgen : ∀ g ∈ polUZgens K (⟨LL.vec⟩ : Letters (Fin N)) {i : Fin N | (i : ℕ) < j}, ∀ x ∈ W, g x ∈ W :=
      fun g hg => generated_submodule_stable _ _ G g hg
    have hR : W ≤ MvPolynomial.restrictSupport K {m | ((chWt LL j 0 m : ℤ) : WithTop ℤ) ≤ (M : WithTop ℤ)} := by
      intro x hx
      rw [MvPolynomial.mem_restrictSupport_iff]
      intro m hm
      have hxL : x ∈ scalarExtension (RingHom.id K) W :=
        Submodule.subset_span ⟨x, hx, MvPolynomial.map_id x⟩
      have hmu := scalarExtension_monomial_weights (⟨LL.vec⟩ : Letters (Fin N)) {i : Fin N | (i : ℕ) < j} (RingHom.id K) W binomial_stable_contains_components
        (fun a k y hy => hgen _ (Or.inr ⟨a, k, rfl⟩) y hy) x hxL m hm
      have := hw _ hmu
      simp only [Set.mem_setOf_eq]
      rw [chWt_eq]
      exact_mod_cast this
    have hS : chStable K LL j W := fun c d x hx => hgen _ (glAct_mem_gens _ _ c d) x hx
    exact le_sSup (show W ∈ {S | S ≤ _ ∧ chStable K LL j S} from ⟨hR, hS⟩) (self_mem_generated_submodule _ _ G)
end Formalism.MainNotions.G.PolBridge
