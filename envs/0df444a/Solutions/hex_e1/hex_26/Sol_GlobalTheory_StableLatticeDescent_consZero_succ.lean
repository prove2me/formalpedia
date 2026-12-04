-- Prove2me | solution 1 for GlobalTheory.StableLatticeDescent.consZero_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:57.144369+00:00
-- url     : https://prove2.me/submissions/c4e6c271-4b14-4fef-9d59-3ab9a5ce1f3d

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_29.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableLatticeDescentUnramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.StableLatticeDescent
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R']
omit [Algebra R R']
namespace GlobalTheory.StableLatticeDescent
theorem _root_.solution (n : ℕ) (w : Fin n → R') (j : Fin n) : consZero n w j.succ = w j := rfl
end GlobalTheory.StableLatticeDescent
