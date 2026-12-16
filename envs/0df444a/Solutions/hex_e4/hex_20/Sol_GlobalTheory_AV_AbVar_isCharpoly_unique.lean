-- Prove2me | solution 1 for GlobalTheory.AV.AbVar.isCharpoly_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:39:10.47128+00:00
-- url     : https://prove2.me/submissions/f6aa4e00-c5b6-432d-8812-23b548d872a8

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_68.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapSurjective
import Definitions.hex_67.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyBaseChangeIffAndDegreeEq
import Definitions.hex_44.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharpolyBcMapIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar
variable {K : Type} [Field K] (L : Type) [Field L] [Algebra K L]
namespace GlobalTheory.AV.AbVar
theorem _root_.solution {A : AbVar K} (f : End A) {P Q : Polynomial ℤ}
    (hP : IsCharpoly f P) (hQ : IsCharpoly f Q) : P = Q :=
  Polynomial.funext fun n => by rw [hP.2.2 n, hQ.2.2 n]
end GlobalTheory.AV.AbVar
