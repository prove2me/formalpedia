-- Prove2me | solution 1 for GlobalTheory.AbDual.one_left_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:39:03.597162+00:00
-- url     : https://prove2.me/submissions/d8f28ef3-47db-4d71-a7ac-bda4dce1fe2a

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Theorems.hex_81.hex_a3.Thm_GlobalTheory_AbDual_mul_left_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S S' : Scheme.{0}} {b : S' ⟶ S}
variable {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G'] {φ : G'.left ⟶ G.left}
namespace GlobalTheory.AbDual
theorem _root_.solution (hφ : IsGrpPullback G' G b φ) {X : Scheme.{0}} {s : X ⟶ S'} {s₀ : X ⟶ S}
    (hs : s ≫ b = s₀) : (1 : Over.mk s ⟶ G').left ≫ φ = (1 : Over.mk s₀ ⟶ G).left := by
  let x₀ : Over.mk s₀ ⟶ G := Over.homMk ((1 : Over.mk s ⟶ G').left ≫ φ) (by
    show _ ≫ G.hom = s₀
    rw [Category.assoc, hφ.1.w, ← Category.assoc, Over.w (1 : Over.mk s ⟶ G')]
    exact hs)
  have e : x₀ = x₀ * x₀ := Over.OverMorphism.ext (by
    have := mul_left_comp hφ hs (x := 1) (y := 1) (x₀ := x₀) (y₀ := x₀) rfl rfl
    rw [_root_.mul_one] at this
    exact this)
  exact congrArg (fun z ↦ z.left) (left_eq_mul.1 e)
end GlobalTheory.AbDual
