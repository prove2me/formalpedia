-- Prove2me | solution 1 for Airr_8XVA1F.lt_add_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:40:59.037704+00:00
-- url     : https://prove2.me/submissions/6f21cce5-40ef-466c-b5dd-a131dda40b02

import Theorems.hex_fe.hex_5c.Thm_Airr_8XVA1F_add_comm_z
import Theorems.hex_43.hex_d3.Thm_Airr_8XVA1F_le_add_right_z

open Airr_8XVA1F

theorem solution (a d : Nat) : a < a + (d + 1) := by
  have h : a + 1 ≤ (a + 1) + d := le_add_right_z (a + 1) d
  have heq : (a + 1) + d = a + (d + 1) := by
    calc
      (a + 1) + d = a + (1 + d) := Nat.add_assoc a 1 d
      _ = a + (d + 1) := congrArg (a + ·) (add_comm_z 1 d)
  exact heq ▸ h
