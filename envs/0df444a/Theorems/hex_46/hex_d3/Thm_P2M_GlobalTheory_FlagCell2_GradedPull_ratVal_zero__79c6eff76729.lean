-- Prove2me | Theorems.hex_46.hex_d3.Thm_P2M_GlobalTheory_FlagCell2_GradedPull_ratVal_zero__79c6eff76729
-- name    : P2M_GlobalTheory_FlagCell2_GradedPull_ratVal_zero__79c6eff76729
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:40:22.145433+00:00
-- url     : https://prove2.me/theorems/46d3b682-8e11-5663-aa5e-195f4e5dbe34
-- title:
--   P2 M Global Theory Flag Cell2 Graded Pull rat Val zero  79c6eff76729: P2 M Global Theory Flag Cell2 Graded Pull rat Val zero  79c6eff76729
-- statement:
--   The P2 M Global Theory Flag Cell2 Graded Pull rat Val zero  79c6eff76729 construction uses the P2 M Global Theory Flag Cell2 Graded Pull rat Val zero  79c6eff76729 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedLineFirstChernFormsPullbackCell.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedLineFirstChernFormsPullbackCell.lean#L24-L28

import Mathlib
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOfValuesSesq
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtFlagCellGradedLinePotentialStatement
import Definitions.hex_fe.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullGramFlagCellFrameStatement
import Definitions.hex_0d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellCoordinatesContDiffAtEtaleChartStatement
import Definitions.hex_2a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenFlagBundleCellAndCoordsRegularStatement
import Definitions.hex_29.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameEventuallyFrameNearComplexPointStatement
import Definitions.hex_7b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramLowerTriangularFactorLowerTriangularConjStatement
import Definitions.hex_5e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramLowerTriangularFactorPosDefPropertiesStatement
import Definitions.hex_94.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlaggedBundleMetricSmoothUnitEtaleChartStatement
import Definitions.hex_a9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlaggedBundleMetricPullGramRefinementStatement
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolomorphicUnitMatrixAtRationalMatrixValuesStatement
import Definitions.hex_95.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLineFirstChernFormsPullbackCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
open GlobalTheory GlobalTheory.FlagCell2 GlobalTheory.FlagCell2.GradedPull

theorem P2M_GlobalTheory_FlagCell2_GradedPull_ratVal_zero__79c6eff76729 {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F} (y : CxPts X.str σ) :
    ratVal (0 : X.Fn) y = 0 := by sorry

alias «GlobalTheory».«FlagCell2».«GradedPull».«ratVal_zero'» := P2M_GlobalTheory_FlagCell2_GradedPull_ratVal_zero__79c6eff76729
