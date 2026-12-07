-- Prove2me | solution 2 for N4Code.rowPermute_flipCol
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:55:32.024623+00:00
-- url     : https://prove2.me/submissions/c39e37e0-f501-4214-a547-71dc409db198

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
set_option autoImplicit true
open scoped BigOperators
noncomputable section
open N4Code
set_option maxRecDepth 1000000
theorem solution (ρ : Equiv (Fin 4) (Fin 4)) (c : Column) :
    rowPermute ρ (flipCol c) = flipCol (rowPermute ρ c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
