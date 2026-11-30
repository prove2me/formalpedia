-- Prove2me | Theorems.hex_35.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_log_dualNorm_consOne_b5cecd8fac01
-- name    : P2M_GroundTheory_Heights__Heights_log_dualNorm_consOne_b5cecd8fac01
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:18.665663+00:00
-- url     : https://prove2.me/theorems/35f70daf-f4d3-5894-b23b-199bdb3974c1
-- title:
--   P2 M Ground Theory Heights  Heights log dual Norm cons One b5cecd8fac01: P2 M Ground Theory Heights  Heights log dual Norm cons One b5cecd8fac01
-- statement:
--   The P2 M Ground Theory Heights  Heights log dual Norm cons One b5cecd8fac01 construction uses the P2 M Ground Theory Heights  Heights log dual Norm cons One b5cecd8fac01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L139-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L139-L145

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

theorem P2M_GroundTheory_Heights__Heights_log_dualNorm_consOne_b5cecd8fac01 {e : ℕ} (y : Fin e → ℂ) :
    Real.log ((HermNorm.std (e + 1)).dualNorm (Fin.cons 1 y)) =
      (1 / 2) * Real.log (1 + ∑ i, ‖y i‖ ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«log_dualNorm_consOne» := P2M_GroundTheory_Heights__Heights_log_dualNorm_consOne_b5cecd8fac01
