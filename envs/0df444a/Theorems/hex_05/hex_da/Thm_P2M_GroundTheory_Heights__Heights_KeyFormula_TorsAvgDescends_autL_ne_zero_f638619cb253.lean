-- Prove2me | Theorems.hex_05.hex_da.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_ne_zero_f638619cb253
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_ne_zero_f638619cb253
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:55:41.686886+00:00
-- url     : https://prove2.me/theorems/05da3b03-412a-5a4d-ba75-fb766f581145
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L ne zero f638619cb253: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L ne zero f638619cb253
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L ne zero f638619cb253 construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L ne zero f638619cb253 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L51-L53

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_ne_zero_f638619cb253 (N : ℕ) (u v : Fin P.g → ℤ) (w : Fin P.g → ℂ) : P.autL N u v w ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«autL_ne_zero» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_ne_zero_f638619cb253
