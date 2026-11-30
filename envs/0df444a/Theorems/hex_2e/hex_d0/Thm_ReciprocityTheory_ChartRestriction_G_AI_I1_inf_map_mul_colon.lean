-- Prove2me | Theorems.hex_2e.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inf_map_mul_colon
-- name    : ReciprocityTheory.ChartRestriction.G.AI.I1.inf_map_mul_colon
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:58:01.146045+00:00
-- url     : https://prove2.me/theorems/2ed03c87-9dc1-4895-80cd-3ecd97e39057
-- title:
--   I1: inf map mul colon
-- statement:
--   The I1 construction uses the inf map mul colon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean#L55-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean#L55-L75

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
variable [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem ReciprocityTheory.ChartRestriction.G.AI.I1.inf_map_mul_colon (I : Ideal (MRingOver F ι)) (g : MRingOver F ι)
    (A B : Submodule F (MRingOver F ι)) (hB : B.map (LinearMap.mulLeft F g) ≤ A) :
    (A ⊓ I.restrictScalars F) ⊓ B.map (LinearMap.mulLeft F g) =
      (B ⊓ (I.colon {g}).restrictScalars F).map (LinearMap.mulLeft F g) := by sorry
