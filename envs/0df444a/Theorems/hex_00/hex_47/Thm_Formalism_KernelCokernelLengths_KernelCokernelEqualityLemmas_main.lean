-- Prove2me | Theorems.hex_00.hex_47.Thm_Formalism_KernelCokernelLengths_KernelCokernelEqualityLemmas_main
-- name    : Formalism.KernelCokernelLengths.KernelCokernelEqualityLemmas.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:32:35.207168+00:00
-- url     : https://prove2.me/theorems/00477d01-cad4-4cf5-84ef-c51cae1ab0ac
-- title:
--   Kernel Cokernel Equality Lemmas: main
-- statement:
--   The Kernel Cokernel Equality Lemmas construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/KerCokerEq.lean#L5-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/KerCokerEq.lean#L5-L30

import Definitions.hex_36.hex_ed.Def_Formalism_JumpKernelCokernel_KerCokerEq
import Definitions.hex_c0.hex_63.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_KerCokerEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.KernelCokernelEqualityLemmas

theorem Formalism.KernelCokernelLengths.KernelCokernelEqualityLemmas.main (O : Type) [CommRing O] (M : Type) [AddCommGroup M] [Module O M]
    (hM : Module.length O M ≠ ⊤) (f : Module.End O M) :
    Module.length O (LinearMap.ker f) = Module.length O (M ⧸ LinearMap.range f) := by sorry
