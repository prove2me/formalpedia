-- Prove2me | solution 1 for GlobalTheory.AbDual.left_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:31:24.52963+00:00
-- url     : https://prove2.me/submissions/9ea58a1f-de36-407c-ab51-4856e117de48

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext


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
namespace GlobalTheory.AbDual
theorem _root_.solution {P Q : Over S} {X : Scheme.{0}} {u v : X ⟶ (P ⊗ Q).left}
    (h₁ : u ≫ (fst P Q).left = v ≫ (fst P Q).left) (h₂ : u ≫ (snd P Q).left = v ≫ (snd P Q).left) : u = v := by
  have w : v ≫ (P ⊗ Q).hom = u ≫ (P ⊗ Q).hom := by
    rw [← Over.w (fst P Q), ← Category.assoc, ← Category.assoc, h₁]
  have e := CartesianMonoidalCategory.hom_ext (Over.homMk u rfl : Over.mk (u ≫ (P ⊗ Q).hom) ⟶ P ⊗ Q)
    (Over.homMk v w) (Over.OverMorphism.ext h₁) (Over.OverMorphism.ext h₂)
  exact congrArg (fun z ↦ z.left) e
end GlobalTheory.AbDual
