-- Prove2me | solution 2 for ULHC.T.memNot_time_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:19:09.736232+00:00
-- url     : https://prove2.me/submissions/6ef7fb10-e544-428f-a803-279b5825a95e

import Mathlib
import Definitions.hex_d9.hex_77.Def_ULHC_Timed_Conn
import Definitions.hex_6c.hex_ce.Def_ULHC_CostStrips
import Definitions.hex_d8.hex_b3.Def_ULHC_Timed_Strips
set_option autoImplicit true
open ULHC ULHC.T
open Finset
theorem solution (e : Edge) (S : Finset Edge) :
    (do let m ← memT e S; pure (!m) : TimeM Bool).time ≤ 1 := by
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
  | (try unfold TimeM; try unfold Bool; try unfold time; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
