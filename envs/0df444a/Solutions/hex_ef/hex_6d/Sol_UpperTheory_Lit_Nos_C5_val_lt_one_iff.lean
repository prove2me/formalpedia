-- Prove2me | solution 1 for UpperTheory.Lit.Nos.C5.val_lt_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:37:13.969574+00:00
-- url     : https://prove2.me/submissions/964f912e-2f3d-496b-8c73-f112cdf1db4d

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_d3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrCongrOfResidueFixedByDecompositionStatement
import Definitions.hex_e3.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingFixedFieldInertiaStatement
import Definitions.hex_d9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOfValuationRingFixedFieldInertiaStatement
import Definitions.hex_de.hex_aa.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_ExistsSchemeModelDescentUnramified
import Definitions.hex_a3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGoodReductionOfUnramifiedAbelianSchemeModelStatement
import Definitions.hex_7c.hex_3c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_HasGoodReductionOfInertiaFixed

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
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Nos UpperTheory.Lit.Nos.C5
open GlobalTheory
namespace UpperTheory.Lit.Nos.C5
theorem _root_.solution {F : Type} [Field F] (A : ValuationSubring F) {x : F} (hx : x ≠ 0) :
    A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]
end UpperTheory.Lit.Nos.C5
