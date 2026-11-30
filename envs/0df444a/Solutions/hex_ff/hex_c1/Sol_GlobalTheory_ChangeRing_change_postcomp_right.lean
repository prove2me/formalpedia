-- Prove2me | solution 1 for GlobalTheory.ChangeRing.change_postcomp_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:26:54.723308+00:00
-- url     : https://prove2.me/submissions/3201e232-d2a3-4ad3-b22c-4ff0062ea8ff

import Mathlib
import Definitions.hex_6e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsGrothendieckAbelianPresheaf
import Theorems.hex_ab.hex_c1.Thm_GlobalTheory_ChangeRing_cmp_apply
import Theorems.hex_fc.hex_91.Thm_GlobalTheory_ChangeRing_cmp_change

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite Abelian
open GlobalTheory GlobalTheory.ChangeRing
universe w w' w'' v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
attribute [local instance] Ext.subsingleton_of_injective
attribute [local instance] isGrothendieckAbelian_sheaf
variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
variable {F F' : Sheaf J (ModuleCat.{1} R)} {G G' : Sheaf J (ModuleCat.{1} S)}
namespace GlobalTheory.ChangeRing
theorem _root_.solution (u : F ⟶ (res J f).obj G) (v : G ⟶ G') (T : Cᵒᵖ ⥤ Type 1) (n : ℕ)
    (x : Ext.{1} ((freeSheaf J R).obj T) F n) :
    (change J f u T n x).comp (Ext.mk₀ v) (add_zero n) = change J f (u ≫ (res J f).map v) T n x := by
  apply (cmp J f T G' n).injective
  rw [cmp_change, cmp_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero, ← cmp_apply, cmp_change, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀]
end GlobalTheory.ChangeRing
