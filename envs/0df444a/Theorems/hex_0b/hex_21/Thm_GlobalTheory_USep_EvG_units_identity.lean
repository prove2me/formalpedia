-- Prove2me | Theorems.hex_0b.hex_21.Thm_GlobalTheory_USep_EvG_units_identity
-- name    : GlobalTheory.USep.EvG.units_identity
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:34:31.364193+00:00
-- url     : https://prove2.me/theorems/0b2180b6-d9a6-59c1-8d42-fe036b10113d
-- title:
--   Ev G: units identity
-- statement:
--   The Ev G construction uses the units identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralExpressionValuesAtDescendedPoint.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralExpressionValuesAtDescendedPoint.lean#L39-L45

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_82.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValMemOfCorrPull
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_74.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBaseWith
import Definitions.hex_c6.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointsProjectionsDefinedOverSubfieldStatement
import Definitions.hex_0e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodGeneratorsValLocalUnitsMulSubfieldStatement
import Definitions.hex_2b.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGeneratorValuesScalarMulLocalUnitStatement
import Definitions.hex_c8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFrameValueLocalUnitsMulSubfieldStatement
import Definitions.hex_66.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterValueMemLocalUnitsMulSubfieldStatement
import Definitions.hex_57.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetryGeneratorValueLocalUnitsMulSubfieldStatement
import Definitions.hex_8e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralExpressionValuesAtDescendedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
open GlobalTheory.Poinc.ThetaOne GlobalTheory.Poinc.Sep GlobalTheory.UT GlobalTheory.FieldBaseChange
noncomputable section
open GlobalTheory GlobalTheory.USep GlobalTheory.USep.EvG

theorem GlobalTheory.USep.EvG.units_identity {U : Type} [CommGroup U] (gO gB gP gC gCn R M2 M3 M4 M5 : U) :
    (gO⁻¹ * gB * M2) ^ 2 * (gP * gC⁻¹ * gB⁻¹ * gO * M3) ^ 2 * (gCn⁻¹ * gC * M4) *
        (gO * gC⁻¹ * gCn⁻¹ * gO * M5)⁻¹ * (R ^ 2)⁻¹ =
      gP ^ 2 * (gO⁻¹ ^ 2 * (R ^ 2)⁻¹) * (M2 ^ 2 * M3 ^ 2 * M4 * M5⁻¹) := by sorry
