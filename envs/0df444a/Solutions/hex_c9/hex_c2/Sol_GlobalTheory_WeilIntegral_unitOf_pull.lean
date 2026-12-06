-- Prove2me | solution 1 for GlobalTheory.WeilIntegral.unitOf_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:53:40.274587+00:00
-- url     : https://prove2.me/submissions/4ad2fd5f-3a60-4bac-990e-ec3aa3ac8488

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
import Definitions.hex_30.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedAbelianCubeFunction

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilIntegral
namespace GlobalTheory.WeilIntegral
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (w : Γ(Sp R, ⊤)ˣ) :
    (unitOf (pullU (spMap φ) ⊤ w) : R') = φ (unitOf w : R) := by
  have e := congrArg (fun q => q.hom w.val) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))
  exact e
end GlobalTheory.WeilIntegral
