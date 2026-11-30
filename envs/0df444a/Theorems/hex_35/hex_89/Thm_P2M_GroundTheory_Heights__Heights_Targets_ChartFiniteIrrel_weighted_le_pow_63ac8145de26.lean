-- Prove2me | Theorems.hex_35.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartFiniteIrrel_weighted_le_pow_63ac8145de26
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ChartFiniteIrrel_weighted_le_pow_63ac8145de26
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:22:11.521727+00:00
-- url     : https://prove2.me/theorems/3589ed4b-54fe-474d-8831-e4db0de022d2
-- title:
--   P2 M Ground Theory Heights  Heights Targets Chart Finite Irrel weighted le pow 63ac8145de26: P2 M Ground Theory Heights  Heights Targets Chart Finite Irrel weighted le pow 63ac8145de26
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Chart Finite Irrel weighted le pow 63ac8145de26 construction uses the P2 M Ground Theory Heights  Heights Targets Chart Finite Irrel weighted le pow 63ac8145de26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartFiniteIrrelPow.lean#L18-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartFiniteIrrelPow.lean#L18-L55

import Mathlib
import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_40.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartFiniteIrrelPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u v w
variable {K : Type u} [Fintype K] {ι : K → Type v} [∀ k, Fintype (ι k)] {F : Type w} [Field F]
  [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem P2M_GroundTheory_Heights__Heights_Targets_ChartFiniteIrrel_weighted_le_pow_63ac8145de26 (t : ℕ) :
    weightedHomogeneousSubmodule F (mw (ι := ι)) (fun _ => t) ≤
      ((Ideal.span (weightedHomogeneousSubmodule F (mw (ι := ι)) (fun _ => 1) : Set (MRingOver F ι))) ^
        t).restrictScalars F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ChartFiniteIrrel».«weighted_le_pow» := P2M_GroundTheory_Heights__Heights_Targets_ChartFiniteIrrel_weighted_le_pow_63ac8145de26
