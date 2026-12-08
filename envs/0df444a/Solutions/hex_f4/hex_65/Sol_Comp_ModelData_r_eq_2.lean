-- Prove2me | solution 2 for Comp.ModelData.r_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:57:32.206718+00:00
-- url     : https://prove2.me/submissions/c6be035d-d1aa-4af4-998d-f30034acf378

import Definitions.hex_2e.hex_09.Def_Comp_Objective
import Definitions.hex_60.hex_52.Def_Comp_ModelData
set_option autoImplicit true
open Comp
theorem solution (d : ModelData) [NeZero d.nAct1] [NeZero d.nAct2]
    (s : Fin d.nStates) (a1 : Fin d.nAct1) (a2 : Fin d.nAct2) :
    d.toCsgQ.r s a1 a2 = (d.stateAt s).rew + (d.transAt s a1 a2).rew := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
