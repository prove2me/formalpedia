-- Prove2me | Theorems.hex_3b.hex_38.Thm_P2M_GroundTheory_Heights__Heights_isMultiHomog_point_50a43e297f77
-- name    : P2M_GroundTheory_Heights__Heights_isMultiHomog_point_50a43e297f77
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:31:07.93149+00:00
-- url     : https://prove2.me/theorems/3b38a73e-cb38-4d07-b107-39fbb5c933cf
-- title:
--   P2 M Ground Theory Heights  Heights is Multi Homog point 50a43e297f77: P2 M Ground Theory Heights  Heights is Multi Homog point 50a43e297f77
-- statement:
--   The P2 M Ground Theory Heights  Heights is Multi Homog point 50a43e297f77 construction uses the P2 M Ground Theory Heights  Heights is Multi Homog point 50a43e297f77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/Statements.lean#L325-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/Statements.lean#L325-L333

import Mathlib
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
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
open MvPolynomial MeasureTheory NumberField
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_isMultiHomog_point_50a43e297f77 (R : Type*) [CommSemiring R] :
    IsMultiHomog 1 (X (0, 0) : MvPolynomial (Fin 1 × Fin 1) R) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«isMultiHomog_point» := P2M_GroundTheory_Heights__Heights_isMultiHomog_point_50a43e297f77
