-- Prove2me | solution 1 for GlobalTheory.DatAtCheck.norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:00:52.663931+00:00
-- url     : https://prove2.me/submissions/7790b42a-ab6f-4c10-ba2a-e705ab128aef

import Mathlib
import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAddRight
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_80.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProperOfSubsingleton
import Definitions.hex_63.hex_52.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_KerMemAbLocus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DatAtCheck
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {p : ℕ} {C : SCF p} {P : PointsOfFlagModel.PtC Y C}
namespace GlobalTheory.DatAtCheck
theorem _root_.solution (A : DatAt Y P) (a : A.R) : ‖fC A a‖ ≤ 1 := (A.f a).2
end GlobalTheory.DatAtCheck
