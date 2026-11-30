-- Prove2me | solution 1 for N4Code.count_replace_0_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:07.394445+00:00
-- url     : https://prove2.me/submissions/ff99d2a3-dc0e-482d-8f6f-9157d287bf69

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_72.hex_f0.Thm_N4Code_count_replace_0_eq
import Theorems.hex_3f.hex_ea.Thm_N4Code_count_replace_0_self

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (h0 : C t = col0) (s' : Column)
    (i : ℕ) (hi : i ≠ 0) (hpos : 0 < count C i) : 0 < count (replaceColumn C t s') i := by
  by_cases his : i = colVal s'
  · have hc : count (replaceColumn C t s') (colVal s') = count C (colVal s') + 1 :=
      count_replace_0_self C t s' h0 (by
        intro h
        exact hi (by rw [his, h]))
    rw [his, hc]
    omega
  · have hc : count (replaceColumn C t s') i = count C i := count_replace_0_eq C t s' h0 hi his
    rw [hc]
    exact hpos
end N4Code
