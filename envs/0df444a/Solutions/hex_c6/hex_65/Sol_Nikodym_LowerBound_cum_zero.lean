-- Prove2me | solution 1 for Nikodym.LowerBound.cum_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:04:25.326115+00:00
-- url     : https://prove2.me/submissions/671a1f19-add9-490e-85c2-d01106ecfb8c

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (S : Set (Fin d → ℕ)) : cum S 0 = layerCard S 0 := by
  simp [cum]
end Nikodym.LowerBound
