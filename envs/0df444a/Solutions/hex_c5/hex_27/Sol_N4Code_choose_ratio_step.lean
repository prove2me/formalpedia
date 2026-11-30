-- Prove2me | solution 1 for N4Code.choose_ratio_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:14.403944+00:00
-- url     : https://prove2.me/submissions/42717617-9a53-49a7-a6d1-db905ce7d2c7

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (n m : ℕ) (hm : m < n) :
    ((Nat.choose n (m + 1) : ℚ) / Nat.choose n m) = ((n : ℚ) - m) / (m + 1) := by
  have hc : 0 < Nat.choose n m := Nat.choose_pos (by omega)
  have h1 := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq n m)
  have h : (Nat.choose n (m + 1) : ℚ) * (m + 1) =
      (Nat.choose n m : ℚ) * ((n : ℚ) - m) := by
    simpa [Nat.cast_mul, Nat.cast_sub (by omega : m ≤ n)] using h1
  field_simp [hc.ne']
  exact h
end N4Code
