-- Prove2me | solution 1 for GlobalTheory.TanPtMod.Tan.hom_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:47:08.028533+00:00
-- url     : https://prove2.me/submissions/654ec84f-e0cf-4afb-9c83-42b7ae4a904e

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
namespace Tan
theorem _root_.solution {I : Type} (s : Finset I) (v : I → Tan x G) : (∑ i ∈ s, v i).hom = ∏ i ∈ s, (v i).hom := by
  have := map_sum (Tan.homAdd (x := x) (G := G)) v s
  exact congrArg Additive.toMul this
end Tan
end GlobalTheory.TanPtMod
