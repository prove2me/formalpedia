-- Prove2me | solution 1 for N4Code.hmaps_rho13_3456_to_1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:00.70854+00:00
-- url     : https://prove2.me/submissions/ac61c593-36fe-4e84-9630-bbcd1b4828a4

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (v : ℕ) (hv : v ∈ ({3,4,5,6} : Finset ℕ)) :
    colVal (rowPermute rho13 (colOfNat v)) ∈ ({1,3,5,6} : Finset ℕ) := by
  simp [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h3 | h4 | h5 | h6 <;> subst v <;> decide
end N4Code
