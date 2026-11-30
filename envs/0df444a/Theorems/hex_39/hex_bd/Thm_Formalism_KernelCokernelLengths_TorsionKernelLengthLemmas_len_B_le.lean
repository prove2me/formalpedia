-- Prove2me | Theorems.hex_39.hex_bd.Thm_Formalism_KernelCokernelLengths_TorsionKernelLengthLemmas_len_B_le
-- name    : Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.len_B_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:09:03.970405+00:00
-- url     : https://prove2.me/theorems/39bdee5e-cc47-540f-8bb2-187be5f819c8
-- title:
--   Torsion Kernel Length Lemmas: len B le
-- statement:
--   The Torsion Kernel Length Lemmas construction uses the len B le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKer.lean#L76-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKer.lean#L76-L99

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
variable {O : Type} [CommRing O] (ℓ : O) (n k : ℕ)

theorem Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.len_B_le :
    Module.length O (PowerSeries O ⧸ J ℓ n k) ≤
      Module.length O (Fin n → O ⧸ Ideal.span {ℓ ^ k}) := by sorry
