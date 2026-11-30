-- Prove2me | Theorems.hex_0c.hex_45.Thm_Formalism_KernelCokernelLengths_TorsionKernelLengthLemmas_len_coker_le
-- name    : Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.len_coker_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:10:30.558281+00:00
-- url     : https://prove2.me/theorems/0c45e8d9-d31a-41f4-b87f-c52b961f2c4a
-- title:
--   Torsion Kernel Length Lemmas: len coker le
-- statement:
--   The Torsion Kernel Length Lemmas construction uses the len coker le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKer.lean#L101-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKer.lean#L101-L128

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

theorem Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.len_coker_le :
    Module.length O ((PowerSeries O ⧸ J ℓ n k) ⧸ LinearMap.range (LinearMap.mulLeft O
      (Ideal.Quotient.mk (J ℓ n k) ((X : PowerSeries O) - C ℓ)))) ≤
      Module.length O (O ⧸ Ideal.span {ℓ ^ k}) := by sorry
