-- Prove2me | Theorems.hex_19.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_linPoly_tailProj_19884eac1c73
-- name    : P2M_GroundTheory_Heights__Heights_linPoly_tailProj_19884eac1c73
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:18.715744+00:00
-- url     : https://prove2.me/theorems/195b6c8a-a63a-59f8-92b7-da97f387ff81
-- title:
--   P2 M Ground Theory Heights  Heights lin Poly tail Proj 19884eac1c73: P2 M Ground Theory Heights  Heights lin Poly tail Proj 19884eac1c73
-- statement:
--   The P2 M Ground Theory Heights  Heights lin Poly tail Proj 19884eac1c73 construction uses the P2 M Ground Theory Heights  Heights lin Poly tail Proj 19884eac1c73 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L22-L23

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

theorem P2M_GroundTheory_Heights__Heights_linPoly_tailProj_19884eac1c73 (e : ℕ) (i : Fin e) : linPoly (tailProj e) i = X i.succ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«linPoly_tailProj» := P2M_GroundTheory_Heights__Heights_linPoly_tailProj_19884eac1c73
