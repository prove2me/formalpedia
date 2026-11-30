-- Prove2me | Theorems.hex_33.hex_19.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_differentiable_f035d0c3c95e
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_differentiable_f035d0c3c95e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:55:55.15357+00:00
-- url     : https://prove2.me/theorems/3319bda3-67c2-51e8-879c-c9a1cd7c8918
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L differentiable f035d0c3c95e: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L differentiable f035d0c3c95e
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L differentiable f035d0c3c95e construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L differentiable f035d0c3c95e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L55-L58

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
open RigSymForm
variable (P : RigSymForm ℂ)

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_differentiable_f035d0c3c95e (N : ℕ) (u v : Fin P.g → ℤ) : Differentiable ℂ (P.autL N u v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«autL_differentiable» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_differentiable_f035d0c3c95e
