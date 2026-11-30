-- Prove2me | Theorems.hex_47.hex_a7.Thm_GlobalTheory_BadCount_tmul_one_mem_nonZeroDivisors_of_field
-- name    : GlobalTheory.BadCount.tmul_one_mem_nonZeroDivisors_of_field
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:27:38.557483+00:00
-- url     : https://prove2.me/theorems/47a74d71-f7e7-50c8-9f97-22342d23f7c5
-- title:
--   Bad Count: tmul one mem non Zero Divisors of field
-- statement:
--   The Bad Count construction uses the tmul one mem non Zero Divisors of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeCardMulFinrankCharacterSpaceBaseChange.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeCardMulFinrankCharacterSpaceBaseChange.lean#L10-L26

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_a7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTraceEquivariantAndInjectiveOfGroupDet
import Definitions.hex_37.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeCardMulFinrankCharacterSpaceBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
open scoped TensorProduct
open GlobalTheory GlobalTheory.BadCount

theorem GlobalTheory.BadCount.tmul_one_mem_nonZeroDivisors_of_field {K L R : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] (d : R) (hd : d ∈ nonZeroDivisors R) :
    ((1 : L) ⊗ₜ[K] d) ∈ nonZeroDivisors (L ⊗[K] R) := by sorry
