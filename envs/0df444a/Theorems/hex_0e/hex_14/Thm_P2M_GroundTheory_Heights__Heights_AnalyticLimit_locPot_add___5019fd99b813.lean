-- Prove2me | Theorems.hex_0e.hex_14.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_locPot_add___5019fd99b813
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_locPot_add___5019fd99b813
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T13:14:40.47897+00:00
-- url     : https://prove2.me/theorems/0e141f41-7e87-4ed4-93b1-47b65d683e89
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit loc Pot add   5019fd99b813: P2 M Ground Theory Heights  Heights Analytic Limit loc Pot add   5019fd99b813
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit loc Pot add   5019fd99b813 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit loc Pot add   5019fd99b813 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Objects.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Objects.lean#L20-L20

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_07.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsOpenKappaOpenNeighbourhood
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ThGe ell errE)
noncomputable section
variable {D : ℕ} {X : Type*} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_locPot_add___5019fd99b813 (P Q : LocPot X) (x y : X) : (P + Q).φ x y = P.φ x y + Q.φ x y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«locPot_add_φ» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_locPot_add___5019fd99b813
