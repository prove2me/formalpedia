-- Prove2me | solution 1 for GlobalTheory.DualOpen.not_isIso_spMap_dnFst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:01:29.764619+00:00
-- url     : https://prove2.me/submissions/1aa5a1e8-7447-4ba8-87b5-c981f03435c8

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Theorems.hex_fe.hex_3a.Thm_GlobalTheory_DualOpen_dnFst_not_injective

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
theorem _root_.solution (k : Type) [CommRing k] [Nontrivial k] : ¬ IsIso (spMap (dnFst k)) := by
  intro h
  have : IsIso (CommRingCat.ofHom (dnFst k)).op := by
    have : IsIso (Scheme.Spec.map (CommRingCat.ofHom (dnFst k)).op) := h
    exact isIso_of_reflects_iso _ Scheme.Spec
  have : IsIso (CommRingCat.ofHom (dnFst k)) := (isIso_op_iff _).1 this
  exact dnFst_not_injective k (ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (dnFst k))).1
end GlobalTheory.DualOpen
