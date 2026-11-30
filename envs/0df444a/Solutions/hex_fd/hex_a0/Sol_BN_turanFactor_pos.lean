-- Prove2me | solution 1 for BN.turanFactor_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:52:55.06307+00:00
-- url     : https://prove2.me/submissions/41ed2f1c-a627-47f8-97e4-6cdca5b88a4f

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph

set_option autoImplicit true
open BN
variable {V : Type*}
namespace BN
theorem _root_.solution (G : SimpleGraph V) (hω : 2 ≤ G.cliqueNum) :
    0 < turanFactor G := by
  have hωr : 1 < (G.cliqueNum : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hω)
  have hinv : (G.cliqueNum : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hωr
  simpa [turanFactor, one_div] using sub_pos.mpr hinv
end BN
