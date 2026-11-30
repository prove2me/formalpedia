-- Prove2me | solution 1 for Nikodym.LowerBound.cum_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:04:41.871199+00:00
-- url     : https://prove2.me/submissions/2aab202b-0f3d-488a-a33b-60aa9992aeb4

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (S : Set (Fin d → ℕ)) (t : ℕ) :
    cum S (t + 1) = cum S t + layerCard S (t + 1) := by
  rw [cum, cum, sum_range_succ]
end Nikodym.LowerBound
