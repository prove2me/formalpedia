-- Prove2me | solution 3 for ClauseBound.Alg.GridNet.gridN_S
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:01:47.78306+00:00
-- url     : https://prove2.me/submissions/89ee8264-d18a-46f7-a861-77d55d16f3ab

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
variable (P : PiecesF) (pad : U) (p d : ℕ) (tr : Bool) (h ℓ y : ℕ)
variable {P pad p d tr h ℓ y}
variable (P pad p d tr h ℓ y)
theorem solution (Rm : Inst (Fin (p * d)) (List Bool)) (a : Fin (nParts p d tr)) :
    (gridN P pad p d tr h ℓ y Rm).S a = words (nMemb p d tr * (p * d) * ℓ) := by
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
  | (try unfold gridN; try unfold pad; try unfold words; first | rfl | omega | ring | norm_num | simp_all | grind)
