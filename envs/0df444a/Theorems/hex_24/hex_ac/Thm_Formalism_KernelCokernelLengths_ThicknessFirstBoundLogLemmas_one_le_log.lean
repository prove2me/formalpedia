-- Prove2me | Theorems.hex_24.hex_ac.Thm_Formalism_KernelCokernelLengths_ThicknessFirstBoundLogLemmas_one_le_log
-- name    : Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas.one_le_log
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:36:42.13381+00:00
-- url     : https://prove2.me/theorems/24ac676b-6ac3-47a7-883e-f49b85c4285c
-- title:
--   Thickness First Bound Log Lemmas: one le log
-- statement:
--   The Thickness First Bound Log Lemmas construction uses the one le log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/ThickA.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/ThickA.lean#L14-L16

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_b8.hex_f0.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ThickA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas
open Filter

theorem Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas.one_le_log (x : ℝ) (hx : 11 ≤ x) : 1 ≤ Real.log x := by sorry
