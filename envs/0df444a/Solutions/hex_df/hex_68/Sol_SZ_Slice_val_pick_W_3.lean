-- Prove2me | solution 3 for SZ.Slice.val_pick_W
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:31:29.645918+00:00
-- url     : https://prove2.me/submissions/f3834766-396a-4d8e-b2e8-88046c7bd199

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold S.sq; first | rfl | simp_all | ring | omega | grind | aesop)
