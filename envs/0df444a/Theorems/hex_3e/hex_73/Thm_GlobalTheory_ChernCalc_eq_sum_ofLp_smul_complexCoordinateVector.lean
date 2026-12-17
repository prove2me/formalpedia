-- Prove2me | Theorems.hex_3e.hex_73.Thm_GlobalTheory_ChernCalc_eq_sum_ofLp_smul_complexCoordinateVector
-- name    : GlobalTheory.ChernCalc.eq_sum_ofLp_smul_complexCoordinateVector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:45:26.939716+00:00
-- url     : https://prove2.me/theorems/3e7366e8-5c62-5183-92e3-d3f3f37703c5
-- title:
--   Chern Calc: eq sum of Lp smul complex Coordinate Vector
-- statement:
--   The Chern Calc construction uses the eq sum of Lp smul complex Coordinate Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTransgressionFormHolomorphicPullback.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTransgressionFormHolomorphicPullback.lean#L14-L16

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_a0.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePowerPullbackHolomorphicStatement
import Definitions.hex_10.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTransgressionFormHolomorphicPullback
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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ChernCalc

theorem GlobalTheory.ChernCalc.eq_sum_ofLp_smul_complexCoordinateVector {n : ℕ} (w : V n) : w = ∑ a, w a • coordVec a := by sorry
