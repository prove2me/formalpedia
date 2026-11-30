-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjHom.isUnit_of_basicOpen_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:00:23.860675+00:00
-- url     : https://prove2.me/submissions/16342b5d-a3fa-4db0-9bf0-c28cae3062b5

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]
open GroundTheory.Arith.SchemeCoh.ProjHom
variable {X : Scheme.{u}}
variable (f : A →+* Γ(X, ⊤)) (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
set_option backward.isDefEq.respectTransparency false
namespace GroundTheory.Arith.SchemeCoh.ProjHom
theorem _root_.solution {Y : Scheme.{u}} (s : Γ(Y, ⊤)) (h : Y.basicOpen s = ⊤) :
    IsUnit s := by
  have hu : IsUnit (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op s) :=
    Y.toRingedSpace.isUnit_res_basicOpen s
  convert! (Y.presheaf.map (eqToHom h.symm).op).hom.isUnit_map hu
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  have : (homOfLE (Y.basicOpen_le s)).op ≫ (eqToHom h.symm).op = 𝟙 (op ⊤) :=
    Subsingleton.elim _ _
  rw [this, CategoryTheory.Functor.map_id]
  rfl
end GroundTheory.Arith.SchemeCoh.ProjHom
