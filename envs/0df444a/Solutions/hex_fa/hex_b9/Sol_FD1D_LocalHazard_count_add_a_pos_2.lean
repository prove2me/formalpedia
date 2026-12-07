-- Prove2me | solution 2 for FD1D.LocalHazard.count_add_a_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:50:25.768787+00:00
-- url     : https://prove2.me/submissions/25a3f4f2-bd29-4ecb-a246-e31f46c59504

import Definitions.hex_5c.hex_65.Def_FD1D_Basic
import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.LocalHazard
theorem solution {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < (k : ℝ) + a := by 
  first | positivity | simp
