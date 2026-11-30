-- Prove2me | Theorems.hex_3f.hex_75.Thm_P2M_GroundTheory_Heights__Heights_dualNorm_std_fc27163b1099
-- name    : P2M_GroundTheory_Heights__Heights_dualNorm_std_fc27163b1099
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:20:10.737056+00:00
-- url     : https://prove2.me/theorems/3f759196-2d8a-59c0-9307-be8ba3207945
-- title:
--   P2 M Ground Theory Heights  Heights dual Norm std fc27163b1099: P2 M Ground Theory Heights  Heights dual Norm std fc27163b1099
-- statement:
--   The P2 M Ground Theory Heights  Heights dual Norm std fc27163b1099 construction uses the P2 M Ground Theory Heights  Heights dual Norm std fc27163b1099 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L136-L137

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

theorem P2M_GroundTheory_Heights__Heights_dualNorm_std_fc27163b1099 {n : ℕ} (x : Fin n → ℂ) : (HermNorm.std n).dualNorm x = √(∑ i, ‖x i‖ ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«dualNorm_std» := P2M_GroundTheory_Heights__Heights_dualNorm_std_fc27163b1099
