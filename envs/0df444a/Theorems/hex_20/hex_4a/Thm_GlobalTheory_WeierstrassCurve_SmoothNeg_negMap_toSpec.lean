-- Prove2me | Theorems.hex_20.hex_4a.Thm_GlobalTheory_WeierstrassCurve_SmoothNeg_negMap_toSpec
-- name    : GlobalTheory.WeierstrassCurve.SmoothNeg.negMap_toSpec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:19:47.518427+00:00
-- url     : https://prove2.me/theorems/204ad486-fd5f-571e-911b-475ced09a0ea
-- title:
--   Smooth Neg: neg Map to Spec
-- statement:
--   The Smooth Neg construction uses the neg Map to Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsNegOriginSmoothLocus.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsNegOriginSmoothLocus.lean#L122-L125

import Mathlib
import Definitions.hex_80.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_OverHomEqIffForallIsAlgClosedAlgebra
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNegOriginSmoothLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.WeierstrassCurve
open GlobalTheory.WeierstrassCurve.SmoothNeg
open HomogeneousIdeal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] (W : WeierstrassCurve R)

theorem GlobalTheory.WeierstrassCurve.SmoothNeg.negMap_toSpec : negMap W ≫ toSpec W = toSpec W := by sorry
