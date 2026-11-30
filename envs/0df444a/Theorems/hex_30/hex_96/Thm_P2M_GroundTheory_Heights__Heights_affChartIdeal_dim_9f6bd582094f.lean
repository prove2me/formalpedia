-- Prove2me | Theorems.hex_30.hex_96.Thm_P2M_GroundTheory_Heights__Heights_affChartIdeal_dim_9f6bd582094f
-- name    : P2M_GroundTheory_Heights__Heights_affChartIdeal_dim_9f6bd582094f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:14.272178+00:00
-- url     : https://prove2.me/theorems/30968edb-c65c-5beb-a785-ced8e53ea5b7
-- title:
--   P2 M Ground Theory Heights  Heights aff Chart Ideal dim 9f6bd582094f: P2 M Ground Theory Heights  Heights aff Chart Ideal dim 9f6bd582094f
-- statement:
--   The P2 M Ground Theory Heights  Heights aff Chart Ideal dim 9f6bd582094f construction uses the P2 M Ground Theory Heights  Heights aff Chart Ideal dim 9f6bd582094f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L56-L60

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_affChartIdeal_dim_9f6bd582094f (e : ℕ) :
    ringKrullDim (MvPolynomial (Fin (e + 1)) ℂ ⧸ affChartIdeal e) = (e : ℕ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«affChartIdeal_dim» := P2M_GroundTheory_Heights__Heights_affChartIdeal_dim_9f6bd582094f
