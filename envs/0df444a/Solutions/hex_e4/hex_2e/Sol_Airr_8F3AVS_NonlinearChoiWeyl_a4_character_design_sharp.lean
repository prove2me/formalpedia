-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.a4_character_design_sharp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:41:00.327511+00:00
-- url     : https://prove2.me/submissions/2566445d-2e28-4347-8e7f-0fca966a0e74

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution :
    a4CharSum 0 = 12 ∧ a4CharSum 1 = 0 ∧ a4CharSum 2 = 0 ∧ a4CharSum 3 = 12 := by decide
