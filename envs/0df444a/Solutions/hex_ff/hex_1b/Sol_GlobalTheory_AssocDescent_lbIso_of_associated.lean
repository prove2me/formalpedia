-- Prove2me | solution 1 for GlobalTheory.AssocDescent.lbIso_of_associated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:52:26.208151+00:00
-- url     : https://prove2.me/submissions/7f6820db-f2ec-4d8b-9381-3a263d9889ab

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_2f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoOfAssociatedGermsFlat
import Theorems.hex_67.hex_1e.Thm_GlobalTheory_AssocDescent_gs_ne_zero
import Theorems.hex_85.hex_ae.Thm_GlobalTheory_AssocDescent_associated_of_flat
import Theorems.hex_46.hex_bb.Thm_GlobalTheory_AssocDescent_exists_unit
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AssocDescent
variable {X Y : Scheme.{0}}
namespace GlobalTheory.AssocDescent
theorem _root_.solution : ∀ (X Y : Scheme.{0}) [IsIntegral X] (f : Y ⟶ X) [Flat f] [Surjective f] (L L' : LB X)
    (s : L.Sec) (s' : L'.Sec), L.IsLB → L'.IsLB → (∃ i, s.f i ≠ 0) →
    (∀ y : Y, ∃ i i', f y ∈ L.U i ∧ f y ∈ L'.U i' ∧
      Associated (gs f y (L.U i) (s.f i)) (gs f y (L'.U i') (s'.f i'))) → LBIso L L' := by
  intro X Y _ f _ _ L L' s s' _ _ hs h
  have h₁ : ∀ (x : X) i i', x ∈ L.U i → x ∈ L'.U i' →
      Associated (gs (𝟙 X) x _ (s.f i)) (gs (𝟙 X) x _ (s'.f i')) := fun x i i' hi hi' => by
    obtain ⟨y, rfl⟩ := f.surjective x
    obtain ⟨k, k', hk, hk', H⟩ := h y
    rw [gs_stalkMap f y _ hk, gs_stalkMap f y _ hk'] at H
    rw [gs_compat s (𝟙 X) (f y) hi hk, gs_compat s' (𝟙 X) (f y) hi' hk']
    exact ((associated_unit_mul_left _ _ (Units.isUnit _)).trans (associated_of_flat f y H)).trans
      (associated_unit_mul_right _ _ (Units.isUnit _))
  have h₂ : ∀ i' i, ∃ w : Γ(X, L'.U i' ⊓ L.U i)ˣ, ∀ y ∈ L'.U i' ⊓ L.U i,
      gs (𝟙 X) y _ (s'.f i') = (gm (𝟙 X) y _ w).val * gs (𝟙 X) y _ (s.f i) := fun i' i => by
    obtain ⟨w, hw⟩ := exists_unit (V := L'.U i' ⊓ L.U i) ((X.presheaf.map (homOfLE inf_le_right).op).hom (s.f i))
      ((X.presheaf.map (homOfLE inf_le_left).op).hom (s'.f i'))
      (fun x hx => by rw [gs_res _ x _ hx]; exact gs_ne_zero s hs x i hx.2)
      (fun x hx => by rw [gs_res _ x _ hx, gs_res _ x _ hx]; exact h₁ x i i' hx.2 hx.1)
    refine ⟨w, fun y hy => ?_⟩
    have := hw y hy
    rwa [gs_res _ y _ hy, gs_res _ y _ hy] at this
  choose w hw using h₂
  refine ⟨⟨fun p => w p.1 p.2⟩, ?_⟩
  rintro ⟨i', i⟩ ⟨k', k⟩
  have le₁ : L'.U i' ⊓ L.U i ⊓ (L'.U k' ⊓ L.U k) ≤ L'.U i' ⊓ L'.U k' := inf_le_inf inf_le_left inf_le_left
  have le₂ : L'.U i' ⊓ L.U i ⊓ (L'.U k' ⊓ L.U k) ≤ L.U i ⊓ L.U k := inf_le_inf inf_le_right inf_le_right
  have le₃ : L'.U i' ⊓ L.U i ⊓ (L'.U k' ⊓ L.U k) ≤ L'.U i' ⊓ L.U i := inf_le_left
  have le₄ : L'.U i' ⊓ L.U i ⊓ (L'.U k' ⊓ L.U k) ≤ L'.U k' ⊓ L.U k := inf_le_right
  suffices H : res le₃ (w i' i) = res le₁ (L'.g i' k') * (res le₂ (L.g i k))⁻¹ * res le₄ (w k' k) from H
  refine unit_ext fun x hx' => ?_
  rw [map_mul, map_mul, map_inv, gm_res _ x _ hx', gm_res _ x _ hx', gm_res _ x _ hx', gm_res _ x _ hx']
  have e := hw i' i x hx'.1
  rw [gs_compat s (𝟙 X) x hx'.1.2 hx'.2.2, gs_compat s' (𝟙 X) x hx'.1.1 hx'.2.1, hw k' k x hx'.2,
    ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul] at e
  have e' := Units.ext (mul_right_cancel₀ (gs_ne_zero s hs x k hx'.2.2) e)
  rw [mul_right_comm, e', mul_inv_cancel_right]
end GlobalTheory.AssocDescent
