-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.adjoint_breaks_quadratic_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:38:28.737485+00:00
-- url     : https://prove2.me/submissions/d46ba07e-856b-4563-ba7f-a41e1283b3a3

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (n : Nat) (hn : n ≥ 3) : n * n > 2 * n := by
  have h : n * n ≥ 3 * n := Nat.mul_le_mul_right n hn
  omega
