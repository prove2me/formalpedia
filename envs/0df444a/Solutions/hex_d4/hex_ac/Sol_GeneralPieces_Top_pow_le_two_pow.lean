-- Prove2me | solution 1 for GeneralPieces.Top.pow_le_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T02:09:03.174996+00:00
-- url     : https://prove2.me/submissions/81325e9d-c178-4463-b0a7-4cd8819b2c0c

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_19.hex_24.Def_GeneralPieces_Group_Lemma
import Definitions.hex_3a.hex_bc.Def_ClauseBound_Alg_Top
import Definitions.hex_87.hex_96.Def_ClauseBound_Alg_TopNet
import Definitions.hex_24.hex_d8.Def_CountKSat_Value
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Definitions.hex_17.hex_9f.Def_GeneralPieces_Top_CaseI

set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Top
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Prog.Count PaddedDescent PaddedDescent.F ClauseBound.Alg CountKSat
namespace GeneralPieces.Top
theorem _root_.solution (K g : ℕ) : K ^ g ≤ 2 ^ (g * Nat.size K) := by
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_size_self K).le g
end GeneralPieces.Top
