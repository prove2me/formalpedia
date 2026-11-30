-- Prove2me | Theorems.hex_21.hex_d0.Thm_GlobalTheory_DepthLow_radius_anti
-- name    : GlobalTheory.DepthLow.radius_anti
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:12:43.274477+00:00
-- url     : https://prove2.me/theorems/21d01d9e-8fd2-5861-a077-a7e6cbc22c29
-- title:
--   Depth Low: radius anti
-- statement:
--   The Depth Low construction uses the radius anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetDepthLowerBoundSaturatedEvenType.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetDepthLowerBoundSaturatedEvenType.lean#L33-L39

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_b4.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_EqZeroOfVecMulTmat
import Definitions.hex_7c.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtBasisMapGood
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TypicalBasisCoordinates
import Definitions.hex_71.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvariaStatement
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthIntegralCoordinatesStatement
import Definitions.hex_a0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeFormalGroupDeterminantPowDepthOfRadiiStatement
import Definitions.hex_66.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerContentValuationDetPowBoundsStatement
import Definitions.hex_df.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAStatement
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Definitions.hex_92.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowCountAllBoundsStatement
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasis
import Definitions.hex_f1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBases
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowEqZeroOfDegreeLt
import Definitions.hex_f8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDepthLowerBoundSaturatedEvenType
import Theorems.hex_37.hex_0d.Thm_GlobalTheory_DepthRadii_radius_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthLow
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}

theorem GlobalTheory.DepthLow.radius_anti {p : ℕ} (hp : 3 ≤ p) {k l : ℤ} (h : k ≤ l) : radius p l ≤ radius p k := by sorry
