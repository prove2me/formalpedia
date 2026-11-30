-- Prove2me | Theorems.hex_25.hex_d2.Thm_GlobalTheory_AlmostEt_Inhab_bot_ne_top_gaussianInt
-- name    : GlobalTheory.AlmostEt.Inhab.bot_ne_top_gaussianInt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:38:23.415003+00:00
-- url     : https://prove2.me/theorems/25d24693-2a5d-5b02-8d55-8e4fdc68ff4d
-- title:
--   Inhab: bot ne top gaussian Int
-- statement:
--   The Inhab construction uses the bot ne top gaussian Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L156-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L156-L161

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab

theorem GlobalTheory.AlmostEt.Inhab.bot_ne_top_gaussianInt : (⊥ : Subalgebra ℤ GaussianInt) ≠ ⊤ := by sorry
