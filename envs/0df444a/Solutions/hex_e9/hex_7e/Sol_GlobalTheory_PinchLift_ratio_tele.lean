-- Prove2me | solution 1 for GlobalTheory.PinchLift.ratio_tele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T14:48:47.780376+00:00
-- url     : https://prove2.me/submissions/6599581f-7575-4c0a-8096-ebb0738e90b1

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_77.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Glues
import Definitions.hex_04.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Matched
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqOfGermsPinchingSquareStatement
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitOfPinchingSquareGluedUnitsStatement
import Definitions.hex_de.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatioUnitOfLineBundleGeneratorsOnOpensStatement
import Definitions.hex_f3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullbackOfLocalUnitGeneratorsStatement
import Definitions.hex_c4.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PinchingSquareGlueLineBundleOfLocalGenerators
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PinchLift
namespace GlobalTheory.PinchLift
theorem _root_.solution {G : Type*} [CommGroup G] (a b c : G) : a * b⁻¹ * (c * a⁻¹) = c * b⁻¹ := by
  rw [mul_comm c, ← _root_.mul_assoc, mul_comm a b⁻¹, mul_inv_cancel_right, mul_comm]
end GlobalTheory.PinchLift
