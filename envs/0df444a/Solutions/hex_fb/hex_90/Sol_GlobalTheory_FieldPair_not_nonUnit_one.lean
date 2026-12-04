-- Prove2me | solution 1 for GlobalTheory.FieldPair.not_nonUnit_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:43:29.858909+00:00
-- url     : https://prove2.me/submissions/6dd99a4c-10fa-4199-9b50-f771f8b453fe

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
set_option autoImplicit false
variable {k K L : Type} [Field k] [Field K] [Field L]
namespace GlobalTheory.FieldPair
namespace _root_.GlobalTheory.FieldPair
theorem _root_.solution (R : Subring K) : ¬ _root_.GlobalTheory.FieldPair.NonUnit R 1 := by
  rintro ⟨-, h | h⟩
  · exact one_ne_zero h
  · exact h (by rw [inv_one]; exact R.one_mem)
end _root_.GlobalTheory.FieldPair
end GlobalTheory.FieldPair
