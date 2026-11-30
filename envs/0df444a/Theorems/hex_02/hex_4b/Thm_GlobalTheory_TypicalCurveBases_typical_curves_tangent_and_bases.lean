-- Prove2me | Theorems.hex_02.hex_4b.Thm_GlobalTheory_TypicalCurveBases_typical_curves_tangent_and_bases
-- name    : GlobalTheory.TypicalCurveBases.typical_curves_tangent_and_bases
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:28:32.458392+00:00
-- url     : https://prove2.me/theorems/024b198d-3158-486a-994f-1176e29bf2cd
-- title:
--   Typical Curve Bases: typical curves tangent and bases
-- statement:
--   The Typical Curve Bases construction uses the typical curves tangent and bases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypicalCurvesTangentAndBases.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypicalCurvesTangentAndBases.lean#L13-L16

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TypicalCurvesOfTypeOfTypicalTangents
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TypicalBasisCoordinates
import Definitions.hex_f1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.TypicalCurveBases

theorem GlobalTheory.TypicalCurveBases.typical_curves_tangent_and_bases : TypicalCurveEigenspace ∧ TypicalCurveBasisExists := by sorry
