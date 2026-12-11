-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.mps_row_snake_buffer_fails_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:25:02.177499+00:00
-- url     : https://prove2.me/submissions/41a81023-220a-478d-a725-dd8c79b19941

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (Lx b : Nat) (hL : 4 ≤ Lx) (hb : b + 3 ≤ 2 * Lx) :
    let a : Nat × Nat := (0, 0)
    let c : Nat × Nat := (0, 1)
    mpsRowSnakeIndex Lx a < 2 ∧
    2 + b ≤ mpsRowSnakeIndex Lx c ∧
    ladderAdj Lx a c := by
  unfold mpsRowSnakeIndex ladderAdj
  simp
  omega
