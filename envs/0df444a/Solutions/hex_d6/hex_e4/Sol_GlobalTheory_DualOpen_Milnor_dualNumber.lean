-- Prove2me | solution 1 for GlobalTheory.DualOpen.Milnor.dualNumber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:01:23.84315+00:00
-- url     : https://prove2.me/submissions/b9bc21b0-1a35-4b35-b0b0-c682931fed72

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Theorems.hex_7e.hex_52.Thm_GlobalTheory_DualOpen_Milnor_of_isPullback
import Theorems.hex_10.hex_f3.Thm_GlobalTheory_DualOpen_dnFst_surjective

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualOpen
variable {S : Scheme.{0}}
variable (A : Over S) [GrpObj A] {U : Over S} (M : LB (A ⊗ U).left)
variable {A M}
namespace GlobalTheory.DualOpen
namespace Milnor
theorem _root_.solution (k : Type) [CommRing k] :
    Milnor (Spec.map (pullback.fst (CommRingCat.ofHom (dnFst k)) (CommRingCat.ofHom (dnFst k))))
      (Spec.map (pullback.snd (CommRingCat.ofHom (dnFst k)) (CommRingCat.ofHom (dnFst k))))
      (spMap (dnFst k)) (spMap (dnFst k)) :=
  Milnor.of_isPullback (IsPullback.of_hasPullback _ _) (dnFst_surjective k)
end Milnor
end GlobalTheory.DualOpen
