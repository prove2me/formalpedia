-- Prove2me | solution 1 for LateralTheory.E.LeafTwResHtpyPf.sh_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:52:18.287837+00:00
-- url     : https://prove2.me/submissions/9cfb9bab-84f6-406c-909d-661eb1c7566a

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_7c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwResHtpyPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwResHtpyPf
namespace LateralTheory.E.LeafTwResHtpyPf
theorem _root_.solution {R : Type} [CommRing R] {P : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} {X : Shv R}
    (φ ψ : (presheafToSheaf Scheme.etaleTopology.{0} _).obj P ⟶ X)
    (h : toSheafify Scheme.etaleTopology.{0} P ≫ φ.hom = toSheafify Scheme.etaleTopology.{0} P ≫ ψ.hom) : φ = ψ := by
  apply ((sheafificationAdjunction Scheme.etaleTopology.{0} _).homEquiv P X).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h
end LateralTheory.E.LeafTwResHtpyPf
