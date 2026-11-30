-- Prove2me | Theorems.hex_1b.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_eq_zero_of_pointOf_eq_zero_7af06bd88cce
-- name    : P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_eq_zero_of_pointOf_eq_zero_7af06bd88cce
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:53:46.027511+00:00
-- url     : https://prove2.me/theorems/1bae4e35-92cf-50e4-9842-4421a00c4147
-- title:
--   P2 M Ground Theory Heights  Heights Cone Integral Components eq zero of point Of eq zero 7af06bd88cce: P2 M Ground Theory Heights  Heights Cone Integral Components eq zero of point Of eq zero 7af06bd8
-- statement:
--   The P2 M Ground Theory Heights  Heights Cone Integral Components eq zero of point Of eq zero 7af06bd88cce construction uses the P2 M Ground Theory Heights  Heights Cone Integral Components eq zero of point Of eq zero 7af06bd88cce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeIntegralComponents.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeIntegralComponents.lean#L22-L29

import Mathlib
import Definitions.hex_9c.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeComponents
import Definitions.hex_2e.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeMeetNull
import Definitions.hex_38.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConePtsIntegral
import Definitions.hex_0e.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PComplexFibreCycle
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_a7.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreDim
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Definitions.hex_95.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
open GroundTheory.Heights₂.Heights.ConeIntegralComponents
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_eq_zero_of_pointOf_eq_zero_7af06bd88cce (h : HermNorm n) {y : EuclideanSpace ℂ (Fin n)}
    (hy : h.pointOf y = 0) : y = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ConeIntegralComponents».«eq_zero_of_pointOf_eq_zero» := P2M_GroundTheory_Heights__Heights_ConeIntegralComponents_eq_zero_of_pointOf_eq_zero_7af06bd88cce
