-- Prove2me | solution 1 for GlobalTheory.Published.DeRhamVectorExtension.Family.Natural.lie_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:34:27.91852+00:00
-- url     : https://prove2.me/submissions/6c8e52e0-3e42-41c3-86d1-b8f3e9888612

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
import Theorems.hex_4b.hex_3f.Thm_GlobalTheory_Published_DeRhamVectorExtension_Family_lie_apply
import Theorems.hex_4c.hex_74.Thm_GlobalTheory_Published_DeRhamVectorExtension_Family_Natural_primPull
import Theorems.hex_3c.hex_54.Thm_GlobalTheory_DeRham_push_apply
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective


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
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme)
open GlobalTheory.Cris (dp0)
open GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.DeRhamVectorExtension
variable {p : ℕ} {e : Family p} {R : Type} [CommRing R] (hR : IsNilpotent (p : R))
  {A B : Over (Sp R)} [GrpObj A] [GrpObj B] (hA : IsAbelianScheme A) (hB : IsAbelianScheme B)
  {G H : PDivGroup p R} (t : G.TorsionTower A) (u : H.TorsionTower B)
variable [Fact p.Prime]
namespace GlobalTheory.Published.DeRhamVectorExtension
namespace Family.Natural
theorem _root_.solution (he : e.Natural) (f : A ⟶ B) [IsMonHom f] (h : HdR A) :
    e.lie hR hB u (push (dp0 R) (𝟙 _) f h) = PDivGroup.lieUnivMap (t.map u f) (e.lie hR hA t h) :=
  LinearMap.ext fun x ↦ by
    obtain ⟨c, rfl⟩ := (e hR hB u).surjective x
    rw [Family.lie_apply, push_apply, ← e.lie_apply hR hA t, he.primPull hR hA hB t u]
    rfl
end Family.Natural
end GlobalTheory.Published.DeRhamVectorExtension
