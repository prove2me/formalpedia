-- Prove2me | solution 2 for GroupTheoreticShannonCapacity.Construction.denom_pos_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:32:01.173488+00:00
-- url     : https://prove2.me/submissions/553dbc9e-da26-422e-b22e-73303d356834

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroupTheoreticShannonCapacity_P0Matrix
import Definitions.hex_4b.hex_de.Def_GroupTheoreticShannonCapacity_MAlpha
import Definitions.hex_86.hex_4a.Def_GroupTheoreticShannonCapacity_Construction
set_option autoImplicit true
open GroupTheoreticShannonCapacity GroupTheoreticShannonCapacity.Construction
open Matrix
theorem solution (n k b r : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b) :
    0 < (r : ℤ) + (k : ℤ) * (b : ℤ) ^ n := by
  try intros
  first
  | positivity
  | exact mul_self_nonneg _
  | (simp only [← sq]; positivity)
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
