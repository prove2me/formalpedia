-- Prove2me | Theorems.hex_1a.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_RegLelongAnnulus_continuous_majorant_0dd58dc25c76
-- name    : P2M_GroundTheory_Heights__Heights_RegLelongAnnulus_continuous_majorant_0dd58dc25c76
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T04:16:23.8048+00:00
-- url     : https://prove2.me/theorems/1af26811-e16e-4ec7-b1f6-a799357073fe
-- title:
--   P2 M Ground Theory Heights  Heights Reg Lelong Annulus continuous majorant 0dd58dc25c76: P2 M Ground Theory Heights  Heights Reg Lelong Annulus continuous majorant 0dd58dc25c76
-- statement:
--   The P2 M Ground Theory Heights  Heights Reg Lelong Annulus continuous majorant 0dd58dc25c76 construction uses the P2 M Ground Theory Heights  Heights Reg Lelong Annulus continuous majorant 0dd58dc25c76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegLelongAnnulus.lean#L356-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegLelongAnnulus.lean#L356-L357

import Mathlib
import Definitions.hex_4d.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegRadialWeight
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_98.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFiniteProjectionCluster
import Definitions.hex_f3.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegLelongAnnulus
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.RegLelongAnnulus
variable {n : ℕ} (x : Fin n → ℂ)

theorem P2M_GroundTheory_Heights__Heights_RegLelongAnnulus_continuous_majorant_0dd58dc25c76 (s : ℝ) : Continuous (majorant x s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RegLelongAnnulus».«continuous_majorant» := P2M_GroundTheory_Heights__Heights_RegLelongAnnulus_continuous_majorant_0dd58dc25c76
