-- Prove2me | solution 2 for ClauseBound.Alg.GridNet.gridN_S
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:58:07.729371+00:00
-- url     : https://prove2.me/submissions/630d701c-a684-4038-bbf7-4a215e19c923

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
  first | rfl | exact Iff.rfl | (ext; rfl)
