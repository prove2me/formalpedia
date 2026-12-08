-- Prove2me | solution 3 for ClauseBound.Alg.GridNet.cross_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:54:16.909471+00:00
-- url     : https://prove2.me/submissions/9439370e-972e-467d-88b7-cee849716e9d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_cc.Def_ClauseBound_Alg_Interfaces
import Definitions.hex_d6.hex_ca.Def_ClauseBound_Grid_Size
import Definitions.hex_2e.hex_77.Def_ClauseBound_Grid_Expand
import Definitions.hex_ea.hex_17.Def_StepMachines_Math_SideNet
import Definitions.hex_8e.hex_69.Def_ClauseBound_Alg_GridNet
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Alg ClauseBound.Alg.GridNet
open Finset Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F
theorem solution {n : ℕ} (x y u v : Bits n) : Pieces.cross x y u v = Cross.X x y u v := by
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
  | (try unfold Pieces.cross; try unfold Cross.X; first | rfl | omega | ring | norm_num | simp_all | grind)
