-- Prove2me | Theorems.hex_25.hex_40.Thm_Formalism_KernelCokernelLengths_IdealPowerSumLemmas_add_pow_mem_span_pow_pow
-- name    : Formalism.KernelCokernelLengths.IdealPowerSumLemmas.add_pow_mem_span_pow_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:47:14.056329+00:00
-- url     : https://prove2.me/theorems/2540104e-b450-4542-bd3e-29cd8f0015c0
-- title:
--   Ideal Power Sum Lemmas: add pow mem span pow pow
-- statement:
--   The Ideal Power Sum Lemmas construction uses the add pow mem span pow pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/IdealPowerSumMem.lean#L5-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/IdealPowerSumMem.lean#L5-L21

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_22.hex_0b.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_IdealPowerSumMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.IdealPowerSumLemmas

theorem Formalism.KernelCokernelLengths.IdealPowerSumLemmas.add_pow_mem_span_pow_pow (R : Type) [CommRing R] (π₀ ℓ : R) (A r : ℕ) :
    (π₀ + ℓ) ^ (A + r - 1) ∈ Ideal.span {π₀ ^ A, ℓ ^ r} := by sorry
