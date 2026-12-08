-- Prove2me | solution 3 for Comp.ModelData.r_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:03:35.730792+00:00
-- url     : https://prove2.me/submissions/88737f65-b2fc-455f-bc1e-d3fe485fadcf

import Definitions.hex_2e.hex_09.Def_Comp_Objective
import Definitions.hex_60.hex_52.Def_Comp_ModelData
set_option autoImplicit true
open Comp
theorem solution (d : ModelData) [NeZero d.nAct1] [NeZero d.nAct2]
    (s : Fin d.nStates) (a1 : Fin d.nAct1) (a2 : Fin d.nAct2) :
    d.toCsgQ.r s a1 a2 = (d.stateAt s).rew + (d.transAt s a1 a2).rew := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold d.toCsgQ.r; try unfold d.stateAt; try unfold rew; first | rfl | omega | ring | norm_num | simp_all | grind)
