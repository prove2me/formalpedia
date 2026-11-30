-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LTE.geom_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:13:12.065983+00:00
-- url     : https://prove2.me/submissions/17d21668-3225-4de1-a659-23993e1bae5d

import Mathlib
import Definitions.hex_9a.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NatCastEqZeroOfNotDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
namespace Formalism.MainNotions.UnusedSlot80.LTE
theorem _root_.solution (x : K) (k : ℕ) :
    ∑ j ∈ Finset.range k, x ^ j =
      (k : K) + (x - 1) * ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range j, x ^ i := by
  rw [Finset.mul_sum]
  have h1 : ∀ j ∈ Finset.range k, (x - 1) * ∑ i ∈ Finset.range j, x ^ i = x ^ j - 1 :=
    fun j _ => by rw [mul_comm, geom_sum_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  ring
end Formalism.MainNotions.UnusedSlot80.LTE
