-- Prove2me | solution 2 for Csg.skirmishK_hide_run_throw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:30:55.441001+00:00
-- url     : https://prove2.me/submissions/b8510f88-e74f-4620-8b63-e46f3075cd5c

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
set_option autoImplicit true
open Csg
theorem solution : skirmishCSG.K .hide .run .throw = PMF.pure .wet := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
