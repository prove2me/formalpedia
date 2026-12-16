-- Prove2me | solution 2 for GlobalTheory.T.exists_intBilinForm_descend_along_surjective
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:29:22.224771+00:00
-- url     : https://prove2.me/submissions/41f00626-89e9-4dc7-b7eb-ef5cc870565d

import Mathlib
import Definitions.hex_35.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntBilinFormDescendAlongSurjective
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_21.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntBilinFormDescendAlongSurjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
theorem solution : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y), Function.Surjective f → ∀ β : LinearMap.BilinForm ℤ X,
  (∀ x, f x = 0 → ∀ y, β x y = 0) → (∀ x, f x = 0 → ∀ y, β y x = 0) →
  ∃ ζ : LinearMap.BilinForm ℤ Y, ∀ x y, ζ (f x) (f y) = β x y := by
  intro X Y _ _ f hf β h1 h2
  set g := Function.surjInv hf with hgdef
  have hg : ∀ y, f (g y) = y := Function.surjInv_eq hf
  have k1 : ∀ a b y', f a = f b → β a y' = β b y' := by
    intro a b y' hab
    have : β (a - b) y' = 0 := h1 (a - b) (by rw [map_sub, hab, sub_self]) y'
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
    exact this
  have k2 : ∀ y a b, f a = f b → β y a = β y b := by
    intro y a b hab
    have : β y (a - b) = 0 := h2 (a - b) (by rw [map_sub, hab, sub_self]) y
    rw [map_sub, sub_eq_zero] at this
    exact this
  refine ⟨LinearMap.mk₂ ℤ (fun y y' => β (g y) (g y')) ?_ ?_ ?_ ?_, ?_⟩
  · intro y1 y2 y'
    rw [k1 (g (y1 + y2)) (g y1 + g y2) _ (by rw [map_add, hg, hg, hg]), map_add, LinearMap.add_apply]
  · intro c y y'
    rw [k1 (g (c • y)) (c • g y) _ (by rw [map_zsmul, hg, hg]), map_zsmul, LinearMap.smul_apply]
  · intro y y1 y2
    rw [k2 _ (g (y1 + y2)) (g y1 + g y2) (by rw [map_add, hg, hg, hg]), map_add]
  · intro c y y'
    rw [k2 _ (g (c • y')) (c • g y') (by rw [map_zsmul, hg, hg]), map_zsmul]
  · intro x y
    rw [LinearMap.mk₂_apply, k1 (g (f x)) x _ (hg _), k2 _ (g (f y)) y (hg _)]
