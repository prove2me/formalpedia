-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.binom_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:34:56.943843+00:00
-- url     : https://prove2.me/submissions/dc476aa0-8107-434d-b048-8ee7b738201e

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl
