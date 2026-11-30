-- Prove2me | Theorems.hex_14.hex_50.Thm_GlobalTheory_Sieg_Model_norm_ee
-- name    : GlobalTheory.Sieg.Model.norm_ee
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:19:40.951872+00:00
-- url     : https://prove2.me/theorems/1450243a-2551-47d1-9a81-7f229335b097
-- title:
--   Model: norm ee
-- statement:
--   The Model construction uses the norm ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MultipliableAndSgNeZero.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MultipliableAndSgNeZero.lean#L47-L48

import Mathlib
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Model

theorem GlobalTheory.Sieg.Model.norm_ee (z : ℂ) : ‖ee z‖ = Real.exp (-(2 * Real.pi * z.im)) := by sorry
