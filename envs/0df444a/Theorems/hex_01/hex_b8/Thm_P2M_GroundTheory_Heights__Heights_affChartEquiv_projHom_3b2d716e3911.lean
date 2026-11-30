-- Prove2me | Theorems.hex_01.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_affChartEquiv_projHom_3b2d716e3911
-- name    : P2M_GroundTheory_Heights__Heights_affChartEquiv_projHom_3b2d716e3911
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:15.166416+00:00
-- url     : https://prove2.me/theorems/01b82536-3df6-5606-8813-f7e5cf1df674
-- title:
--   P2 M Ground Theory Heights  Heights aff Chart Equiv proj Hom 3b2d716e3911: P2 M Ground Theory Heights  Heights aff Chart Equiv proj Hom 3b2d716e3911
-- statement:
--   The P2 M Ground Theory Heights  Heights aff Chart Equiv proj Hom 3b2d716e3911 construction uses the P2 M Ground Theory Heights  Heights aff Chart Equiv proj Hom 3b2d716e3911 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L32-L44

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

theorem P2M_GroundTheory_Heights__Heights_affChartEquiv_projHom_3b2d716e3911 (e : ℕ) (a : MvPolynomial (Fin e) ℂ) :
    affChartEquiv e (projHom (affChartIdeal e) (tailProj e) a) = a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«affChartEquiv_projHom» := P2M_GroundTheory_Heights__Heights_affChartEquiv_projHom_3b2d716e3911
