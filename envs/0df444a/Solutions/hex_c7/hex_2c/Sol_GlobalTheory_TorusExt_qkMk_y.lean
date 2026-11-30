-- Prove2me | solution 1 for GlobalTheory.TorusExt.qkMk_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:18:03.837127+00:00
-- url     : https://prove2.me/submissions/85965f9f-4a8f-465b-9cfe-ae925582170c

import Mathlib
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable (hB : D.TauBimult) {k : ℕ}
namespace GlobalTheory.TorusExt
theorem _root_.solution (y : D.X) (g : GtPtF D F) (h : k • g = iota hB F y) : (qkMk hB y g h).y = y := rfl
end GlobalTheory.TorusExt
