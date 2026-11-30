-- Prove2me | Theorems.hex_29.hex_80.Thm_Formalism_KernelCokernelLengths_DeterminantLengthLemmas_ord_prod
-- name    : Formalism.KernelCokernelLengths.DeterminantLengthLemmas.ord_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:37:13.961812+00:00
-- url     : https://prove2.me/theorems/29800fba-cedd-4522-9441-9743e8262761
-- title:
--   Determinant Length Lemmas: ord prod
-- statement:
--   The Determinant Length Lemmas construction uses the ord prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/DetLen.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/DetLen.lean#L7-L15

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_c2.hex_94.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_DetLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.DeterminantLengthLemmas
open Module

theorem Formalism.KernelCokernelLengths.DeterminantLengthLemmas.ord_prod {O : Type} [CommRing O] [IsDomain O] {ι : Type} (s : Finset ι) (a : ι → O)
    (ha : ∀ i, a i ≠ 0) :
    Ring.ord O (∏ i ∈ s, a i) = ∑ i ∈ s, Ring.ord O (a i) := by sorry
