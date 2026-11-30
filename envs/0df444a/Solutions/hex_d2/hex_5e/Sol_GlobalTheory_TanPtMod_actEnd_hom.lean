-- Prove2me | solution 1 for GlobalTheory.TanPtMod.actEnd_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:47:11.620831+00:00
-- url     : https://prove2.me/submissions/3df265c1-c164-4b2f-8c12-99cfc0ca8e26

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjTangentVectorAddAtPoint
import Definitions.hex_1f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EpsZeroPtEpsScalePt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.GrpTangentPt
noncomputable section
open GlobalTheory GlobalTheory.TanPtMod
variable {S : Scheme.{0}} {k : Type} [CommRing k] (x : Sp k ⟶ S)
variable (G : Over S) [GrpObj G] [IsCommMonObj G]
variable {x G}
namespace GlobalTheory.TanPtMod
theorem _root_.solution {O : Type} [Ring O] (a : OActN O G) (b : O) (v : Tan x G) :
    (actEnd a b v).hom = v.hom ≫ a.act b := rfl
end GlobalTheory.TanPtMod
