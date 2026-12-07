-- Prove2me | solution 2 for AaronsonAmbainis.Pack.gate_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:01:54.417081+00:00
-- url     : https://prove2.me/submissions/a3e67e1a-0832-44aa-a837-6fdc423c8daa

import Definitions.hex_9c.hex_a5.Def_AaronsonAmbainis_RowDefs
import Definitions.hex_a5.hex_49.Def_AaronsonAmbainis_Pack_Gate
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Pack
theorem solution (M : ℕ) (hM : 0 < M) : 0 < ⌈Real.pi * (M : ℝ) / 2⌉₊ := by 
  first | positivity | simp
