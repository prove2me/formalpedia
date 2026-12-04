-- Prove2me | solution 1 for GroundTheory.GroupCoh.exists_cupH_of_tate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:52:02.924812+00:00
-- url     : https://prove2.me/submissions/c66f0a27-4632-40a3-82fe-92c3108ac72c

import Mathlib
import Definitions.hex_d9.hex_0b.Def_GroundTheory_TateCohomology_TateCup
import Definitions.hex_66.hex_3e.Def_GroundTheory_TateCohomology_CupTateShift
import Definitions.hex_26.hex_07.Def_GroundTheory_TateCohomology_CupTateNatural
import Definitions.hex_7e.hex_4e.Def_GroundTheory_TateCohomology_CupFunctorial
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_e5.hex_25.Def_GroundTheory_ProfiniteCohomology_ClassFormations_HighFinite
import Theorems.hex_87.hex_07.Thm_GroundTheory_GroupCoh_map_topBackHom_map_subtype
import Theorems.hex_fd.hex_39.Thm_GroundTheory_GroupCoh_topBack_rightUnitor
import Theorems.hex_29.hex_8c.Thm_GroundTheory_GroupCoh_exists_cupH_top
import Theorems.hex_1b.hex_9e.Thm_GroundTheory_GroupCoh_IsTateDelta_comp
import Theorems.hex_a9.hex_df.Thm_GroundTheory_GroupCoh_IsTateDelta_ext
import Theorems.hex_de.hex_41.Thm_GroundTheory_GroupCoh_augCocycle_apply
import Theorems.hex_9a.hex_6a.Thm_GroundTheory_GroupCoh_coe_invariantsLE
import Theorems.hex_c8.hex_bf.Thm_GroundTheory_GroupCoh_coe_invariantsTransport
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_GroupCoh_coe_transferInv
import Theorems.hex_39.hex_b3.Thm_GroundTheory_GroupCoh_coindConst_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_ef.hex_77.Thm_GroundTheory_GroupCoh_map_resTensorHom_cupH
import Theorems.hex_ee.hex_58.Thm_P2M_GroundTheory_GroupCoh_augSES_obj_X__c9c9f6b83d2f
import Theorems.hex_6a.hex_98.Thm_P2M_GroundTheory_GroupCoh_augSES_obj_X__d7360f095d2c
import Theorems.hex_e7.hex_6d.Thm_P2M_GroundTheory_GroupCoh_augSES_obj_X__f61122e4f661
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_d0.hex_66.Thm_P2M_GroundTheory_GroupCoh_pullbackSESHom____2eb40945c3eb
import Theorems.hex_76.hex_a4.Thm_P2M_GroundTheory_GroupCoh_pullbackSESHom____538251148457
import Theorems.hex_3e.hex_cd.Thm_P2M_GroundTheory_GroupCoh_pullbackSESHom____b79bf12ff0ad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.augCocycle_apply
attribute [local simp] GroundTheory.GroupCoh.coe_invariantsLE
attribute [local simp] GroundTheory.GroupCoh.coe_invariantsTransport
attribute [local simp] GroundTheory.GroupCoh.coe_transferInv
attribute [local simp] GroundTheory.GroupCoh.coindConst_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] P2M_GroundTheory_GroupCoh_augSES_obj_X__c9c9f6b83d2f
attribute [local simp] P2M_GroundTheory_GroupCoh_augSES_obj_X__d7360f095d2c
attribute [local simp] P2M_GroundTheory_GroupCoh_augSES_obj_X__f61122e4f661
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_GroupCoh_pullbackSESHom____2eb40945c3eb
attribute [local simp] P2M_GroundTheory_GroupCoh_pullbackSESHom____538251148457
attribute [local simp] P2M_GroundTheory_GroupCoh_pullbackSESHom____b79bf12ff0ad



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory MonoidalCategory groupCohomology Rep
variable {Γ : Type} [Group Γ] [Fintype Γ] (M : Rep ℤ Γ) (u : groupCohomology M 2)
  (h1 : ∀ S : Subgroup Γ, Limits.IsZero (groupCohomology (res S.subtype M) 1))
  (h2 : ∀ S : Subgroup Γ,
    addOrderOf (groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u) = Nat.card S)
  (h3 : ∀ (S : Subgroup Γ) (y : groupCohomology (res S.subtype M) 2),
    ∃ m : ℤ, y = m • groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u)
include h1 h2 h3
namespace GroundTheory.GroupCoh
theorem _root_.solution (n : ℕ) [NeZero n] (x : groupCohomology M (n + 2)) :
    ∃ y : groupCohomology (Rep.trivial ℤ Γ ℤ) n, (∃ m : ℕ, m ≠ 0 ∧ m • y = 0) ∧
      x = map (MonoidHom.id Γ) (ρ_ M).hom (n + 2) (cupH (add_comm 2 n) u y) := by
  classical
  obtain ⟨y, ⟨m, hm, hmy⟩, hx⟩ := exists_cupH_top M u h1 h2 h3 n
    (map (⊤ : Subgroup Γ).subtype (𝟙 _) (n + 2) x)
  refine ⟨map (topHom Γ) topBackTrivialHom n y, ⟨m, hm, by rw [← map_nsmul, hmy, map_zero]⟩, ?_⟩
  have hback := map_topBackHom_map_subtype M (n + 2) x
  rw [hx] at hback
  rw [← hback]
  have e1 := map_comp (MonoidHom.id (⊤ : Subgroup Γ)) (topHom Γ)
    (ρ_ (res (⊤ : Subgroup Γ).subtype M)).hom (topBackHom M) (n + 2)
  have e2 := map_comp (topHom Γ) (MonoidHom.id Γ)
    (resTensorHom (topHom Γ) (topBackHom M) topBackTrivialHom) (ρ_ M).hom (n + 2)
  have e3 : map ((MonoidHom.id (⊤ : Subgroup Γ)).comp (topHom Γ))
      ((resFunctor (topHom Γ)).map (ρ_ (res (⊤ : Subgroup Γ).subtype M)).hom ≫ topBackHom M) (n + 2) =
      map ((topHom Γ).comp (MonoidHom.id Γ))
      ((resFunctor (MonoidHom.id Γ)).map (resTensorHom (topHom Γ) (topBackHom M) topBackTrivialHom) ≫
        (ρ_ M).hom) (n + 2) := by
    exact map_congr (MonoidHom.ext fun _ => rfl) (topBack_rightUnitor M) (n + 2)
  have e4 := congrArg (fun f => f.hom (cupH (add_comm 2 n)
    (map (⊤ : Subgroup Γ).subtype (𝟙 (res (⊤ : Subgroup Γ).subtype M)) 2 u) y)) (e1.symm.trans (e3.trans e2))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e4
  rw [e4, map_resTensorHom_cupH, map_topBackHom_map_subtype]
end GroundTheory.GroupCoh
