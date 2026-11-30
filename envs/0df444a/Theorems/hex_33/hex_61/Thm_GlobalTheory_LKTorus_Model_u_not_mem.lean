-- Prove2me | Theorems.hex_33.hex_61.Thm_GlobalTheory_LKTorus_Model_u_not_mem
-- name    : GlobalTheory.LKTorus.Model.u_not_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:05:40.197853+00:00
-- url     : https://prove2.me/theorems/33613726-8b76-549b-8810-56f9eac5588f
-- title:
--   Model: u not mem
-- statement:
--   The Model construction uses the u not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SubsingletonComplex.lean#L70-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SubsingletonComplex.lean#L70-L82

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_e9.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsingletonComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKTorus GlobalTheory.LKTorus.Model
open Complex

theorem GlobalTheory.LKTorus.Model.u_not_mem : (⟨u, u_mem⟩ : fixU ℝ conjCC) ∉ normSub ℝ conjCC := by sorry
