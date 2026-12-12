-- Prove2me | solution 1 for LovaszTriangleFree.unitary_norm_weil_threshold_q_ge_15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:42:32.705797+00:00
-- url     : https://prove2.me/submissions/297cb2e7-7292-4d5a-b1d1-840dbb1b290f

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (q : Nat) (hq : 15 ≤ q) :
    16 * q < (q + 1) * (q + 1) := by nlinarith