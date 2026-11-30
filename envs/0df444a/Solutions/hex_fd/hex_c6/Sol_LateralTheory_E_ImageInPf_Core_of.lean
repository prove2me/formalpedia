-- Prove2me | solution 1 for LateralTheory.E.ImageInPf.Core_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:46:42.095478+00:00
-- url     : https://prove2.me/submissions/0ca1cfbb-0214-47bd-a633-08536c0ae170

import Definitions.hex_f5.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_IsClosedImmersionOfCover
import Definitions.hex_b0.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_ImageInPf
import Theorems.hex_f3.hex_7c.Thm_LateralTheory_E_ImageInPf_image_in_red
import Theorems.hex_46.hex_7e.Thm_LateralTheory_E_ImageInPf_covered_red
import Theorems.hex_9e.hex_b4.Thm_LateralTheory_E_ImageInPf_GraphT_of
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_1f.hex_4b.Thm_LateralTheory_E_CorePf2_isClosedImmersion_of_cover
import Theorems.hex_51.hex_47.Thm_LateralTheory_E_CorePf2_range_closed
import Theorems.hex_56.hex_5a.Thm_LateralTheory_E_CorePf_inf_nonempty
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.ImageInPf
namespace LateralTheory.E.ImageInPf
theorem _root_.solution : LateralTheory.E.ChowGraphCut.Core := by
  intro S X₁ p₁ _ hX n U Pj qj W e P q π hUn hUc hsep he hc hπ hUP
  obtain ⟨x₀⟩ : Nonempty X₁ := inferInstance
  obtain ⟨j₀, -⟩ := hUc x₀
  let V₀ : X₁.Opens := Finset.univ.inf U
  have hV₀ : ∀ j, V₀ ≤ U j := fun j => Finset.inf_le (Finset.mem_univ j)
  obtain ⟨x, hx⟩ := LateralTheory.E.CorePf.inf_nonempty U hUn _ ⟨j₀, Finset.mem_univ _⟩
  obtain ⟨V', hVa, hxV, hVle⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X₁.isBasis_affineOpens (U := V₀) hx
  obtain ⟨V, rfl⟩ : ∃ V : X₁.Opens, V = V' := ⟨V', rfl⟩
  replace hVa : IsAffineOpen V := hVa
  have hV : ∀ j, (V : X₁.Opens) ≤ U j := fun j => hVle.trans (hV₀ j)
  obtain ⟨g, ⟨hg1, hg2⟩, -⟩ := hUP ((V : X₁.Opens).ι ≫ p₁) (fun j => X₁.homOfLE (hV j) ≫ e j ≫ (W j).ι) (by
    intro j
    simp only [Category.assoc, hc j, Scheme.homOfLE_ι_assoc])
  let γ : (V : X₁.Opens).toScheme ⟶ pullback p₁ q := pullback.lift (V : X₁.Opens).ι g hg1.symm
  have hγ1 : γ ≫ pullback.fst p₁ q = (V : X₁.Opens).ι := pullback.lift_fst _ _ _
  have hγ2 : ∀ j, γ ≫ pullback.snd p₁ q ≫ π j = X₁.homOfLE (hV j) ≫ e j ≫ (W j).ι := by
    intro j; rw [pullback.lift_snd_assoc, hg2 j]
  refine ⟨γ.image, γ.imageι, V, γ.toImage, inferInstance,
    LateralTheory.E.CorePf2.isClosedImmersion_of_cover _ (fun j => π j ⁻¹ᵁ W j) (LateralTheory.E.CorePf2.range_closed p₁ q γ)
      (covered_red p₁ n U Pj qj W e P q π hUc hsep hc hπ V hV γ hγ1 hγ2)
      (fun j => ?_), ⟨x, hxV⟩, ?_⟩
  · obtain ⟨Z, t, a, ht, hts, hat⟩ := GraphT_of p₁ n U Pj qj W e P q π hUc hsep he hc hπ V hVa hV γ hγ1 hγ2 j
    obtain ⟨b, hb⟩ := image_in_red γ _ t a hat
    rw [morphismRestrict_comp, ← hb, Category.assoc]
    have : IsClosedImmersion (b ≫ t) := by rw [hb]; infer_instance
    have : IsClosedImmersion b := IsClosedImmersion.of_comp_isClosedImmersion b t
    exact @IsClosedImmersion.comp _ _ _ b _ this hts
  · rw [Scheme.Hom.toImage_imageι_assoc, hγ1]
end LateralTheory.E.ImageInPf
