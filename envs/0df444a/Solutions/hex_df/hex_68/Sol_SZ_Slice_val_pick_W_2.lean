-- Prove2me | solution 2 for SZ.Slice.val_pick_W
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:48:39.281008+00:00
-- url     : https://prove2.me/submissions/969428ec-23fc-4d18-8ee3-401f7448fc40

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Definitions.hex_39.hex_a8.Def_SZ_DigitParity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Definitions.hex_d1.hex_28.Def_SZ_Slice
set_option autoImplicit false
open SZ
open Filter Topology
open SZ.Slice
variable (S : Slice)
theorem solution (w₀ : ℝ) (k : ℕ) :
    S.val (S.pick (S.W w₀ k)) = (S.dA w₀ k : ℝ) + (S.dB w₀ k : ℝ) * S.sq := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
