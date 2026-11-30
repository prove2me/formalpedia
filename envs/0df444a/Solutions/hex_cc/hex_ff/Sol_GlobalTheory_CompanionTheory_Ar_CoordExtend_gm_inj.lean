-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordExtend.gm_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:19:45.661634+00:00
-- url     : https://prove2.me/submissions/cf7f7dbb-a6bd-4fe5-8574-dd820db4605b

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.CoordExtend
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.CoordExtend
theorem _root_.solution {ξ : Spec (CommRingCat.of Ω) ⟶ X} (hG : IsCptGen ξ) {p : X} (h : genPt ξ ⤳ p) :
    Function.Injective (gm ξ h) :=
  hG.inj ⟨p, h⟩
end GlobalTheory.CompanionTheory.Ar.CoordExtend
