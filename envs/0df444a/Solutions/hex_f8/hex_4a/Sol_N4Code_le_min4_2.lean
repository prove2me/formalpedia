-- Prove2me | solution 2 for N4Code.le_min4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:19:37.975997+00:00
-- url     : https://prove2.me/submissions/ba045659-f3db-4fa8-a216-ba887390b6af

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution {x a b c d : ℕ} (h0 : x ≤ a) (h1 : x ≤ b) (h2 : x ≤ c) (h3 : x ≤ d) :
    x ≤ min a (min b (min c d)) := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | exact mul_self_nonneg _
  | (simp only [← sq]; positivity)
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
  | (try unfold min; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
