-- Prove2me | Theorems.hex_07.hex_1b.Thm_Formalism_KernelCokernelLengths_TorsionKernelLengthLemmas_len_quot_pow
-- name    : Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.len_quot_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:09:34.582926+00:00
-- url     : https://prove2.me/theorems/071bd010-ea70-40e4-a75a-9c258469d609
-- title:
--   Torsion Kernel Length Lemmas: len quot pow
-- statement:
--   The Torsion Kernel Length Lemmas construction uses the len quot pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKer.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKer.lean#L9-L14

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

theorem Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.len_quot_pow {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) (u : Oˣ) (v : ℕ) :
    Module.length O (O ⧸ Ideal.span {(u : O) * ϖ ^ v}) = v := by sorry
