-- Prove2me | Theorems.hex_27.hex_60.Thm_Formalism_KernelCokernelLengths_TorsionKernelLengthLemmas_ker_eq_coker
-- name    : Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.ker_eq_coker
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:09:01.59186+00:00
-- url     : https://prove2.me/theorems/276037fb-c105-573d-8329-1996ca409499
-- title:
--   Torsion Kernel Length Lemmas: ker eq coker
-- statement:
--   The Torsion Kernel Length Lemmas construction uses the ker eq coker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKer.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKer.lean#L16-L34

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_3b.hex_8c.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas
open PowerSeries

theorem Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.ker_eq_coker {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
    (hM : Module.length O M ≠ ⊤) (f : Module.End O M) :
    Module.length O (LinearMap.ker f) = Module.length O (M ⧸ LinearMap.range f) := by sorry
