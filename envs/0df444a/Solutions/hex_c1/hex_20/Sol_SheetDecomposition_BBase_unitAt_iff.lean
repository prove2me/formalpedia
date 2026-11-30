-- Prove2me | solution 1 for SheetDecomposition.BBase.unitAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:14:58.246449+00:00
-- url     : https://prove2.me/submissions/e9784382-9c0d-4197-a4bb-ec4125e6e810

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_61.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_PrimeIdealOfFromSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.BBase
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace SheetDecomposition.BBase
theorem _root_.solution (hξ : IsCptGen ξ) (q : Cpt ξ) (g : X.presheaf.stalk q.1) :
    unitAt ξ q (genMap ξ q g) ↔ IsUnit g := by
  constructor
  · rintro ⟨h0, -, t, ht⟩
    refine IsUnit.of_mul_eq_one t (hξ.inj q ?_)
    rw [map_mul, ht, map_one, mul_inv_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    exact ⟨(u.isUnit.map (genMap ξ q)).ne_zero, ⟨_, rfl⟩, ⟨_, map_units_inv (genMap ξ q) u⟩⟩
end SheetDecomposition.BBase
