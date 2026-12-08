-- Prove2me | solution 3 for FD1D.LocalHazard.count_add_a_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:00:51.024263+00:00
-- url     : https://prove2.me/submissions/578daa30-05e0-4695-86cf-0cba0b5b6066

import Definitions.hex_5c.hex_65.Def_FD1D_Basic
import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.LocalHazard
theorem solution {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < (k : ℝ) + a := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
