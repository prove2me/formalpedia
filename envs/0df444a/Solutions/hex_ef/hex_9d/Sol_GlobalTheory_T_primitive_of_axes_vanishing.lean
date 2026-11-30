-- Prove2me | solution 1 for GlobalTheory.T.primitive_of_axes_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:21:59.800414+00:00
-- url     : https://prove2.me/submissions/e086c3f1-fac0-4bfc-ba98-74d07bed991e

import Mathlib
import Definitions.hex_0b.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveOfAxesVanishing
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_29.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveOfAxesVanishingStatement
import Theorems.hex_a0.hex_d8.Thm_GlobalTheory_AbCoh_PrimLift_primO1_of_axesO1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A], AxesVanishingStructureSheafDegOne A → StructureSheafH1Primitive A := by
  first | exact @GlobalTheory.AbCoh.PrimLift.primO1_of_axesO1 | exact GlobalTheory.AbCoh.PrimLift.primO1_of_axesO1 | (intros; apply GlobalTheory.AbCoh.PrimLift.primO1_of_axesO1 <;> assumption)
end _root_.GlobalTheory.T
