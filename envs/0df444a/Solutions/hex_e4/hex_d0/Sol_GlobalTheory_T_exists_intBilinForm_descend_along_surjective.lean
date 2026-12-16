-- Prove2me | solution 1 for GlobalTheory.T.exists_intBilinForm_descend_along_surjective
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:21:35.164038+00:00
-- url     : https://prove2.me/submissions/6185fe4e-459b-43c9-9fd9-90f1bbf462eb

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
  choose s hs using hf
  have L : ∀ a b, f a = f b → ∀ z, β a z = β b z := by
    intro a b hab z
    have hk : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have := h1 _ hk z
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
    exact this
  have R : ∀ a b, f a = f b → ∀ z, β z a = β z b := by
    intro a b hab z
    have hk : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have := h2 _ hk z
    rw [map_sub, sub_eq_zero] at this
    exact this
  refine ⟨LinearMap.mk₂ ℤ (fun y y' => β (s y) (s y')) ?_ ?_ ?_ ?_, ?_⟩
  · intro y1 y2 y'
    rw [L (s (y1 + y2)) (s y1 + s y2) (by rw [map_add, hs, hs, hs])]
    simp
  · intro c y y'
    rw [L (s (c • y)) (c • s y) (by rw [map_zsmul, hs, hs])]
    simp
  · intro y y1 y2
    rw [R (s (y1 + y2)) (s y1 + s y2) (by rw [map_add, hs, hs, hs])]
    simp
  · intro c y y'
    rw [R (s (c • y')) (c • s y') (by rw [map_zsmul, hs, hs])]
    simp
  · intro x y
    simp only [LinearMap.mk₂_apply]
    rw [L _ x (hs _), R _ y (hs _)]
