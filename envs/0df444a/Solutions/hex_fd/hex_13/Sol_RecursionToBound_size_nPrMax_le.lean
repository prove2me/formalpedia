-- Prove2me | solution 1 for RecursionToBound.size_nPrMax_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:00:19.164652+00:00
-- url     : https://prove2.me/submissions/f42b140f-d4c0-4e2a-b323-c4ae5cc0cc10

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_12.hex_be.Def_RecursionToBound_Defs
import Definitions.hex_50.hex_a3.Def_VariableBound_Top_ArithDefs
import Definitions.hex_02.hex_bd.Def_RecursionToBound_Numbers
import Definitions.hex_63.hex_44.Def_VariableBound_Top_ArithNat
import Definitions.hex_ea.hex_0a.Def_UniformInK_Top_ArithMaster
import Definitions.hex_d8.hex_ad.Def_VariableBound_Net_Main
import Definitions.hex_1d.hex_de.Def_VariableBound_Net_StepCost
import Definitions.hex_d2.hex_dc.Def_VariableBound_Printed_VariablesA_Level
import Definitions.hex_13.hex_0b.Def_VariableBound_Printed_VariablesA_Arith
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_85.hex_b4.Def_ClauseBound_Alg_TopArith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Definitions.hex_43.hex_e9.Def_RecursionToBound_OneOutput
import Theorems.hex_cd.hex_71.Thm_Groundwork_RebalanceArith_size_le
import Theorems.hex_da.hex_d6.Thm_VariableBound_Net_Main_nPrMax
import Theorems.hex_84.hex_40.Thm_VariableBound_Net_Main_size


set_option autoImplicit false
section
section
open RecursionToBound
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.TopArith ClauseBound.ParityChecks UniformInK VariableBound.Net MainTheoremForms VariableBound.Paper
namespace RecursionToBound
theorem _root_.solution (K n Δ : ℕ) : Nat.size (nPrMax K n Δ) ≤ 3 * K ^ 8 * (3 * K ^ 8) * 2 * Nat.size (objMax n Δ) + 1 := by
  rw [Nat.size_le]
  unfold nPrMax PaddedDescent.F.Mark.nProf
  calc (objMax n Δ + 1) ^ (3 * K ^ 8 * (3 * K ^ 8) * 2) ≤ (2 ^ Nat.size (objMax n Δ)) ^ (3 * K ^ 8 * (3 * K ^ 8) * 2) := Nat.pow_le_pow_left (Nat.lt_size_self _) _
    _ = 2 ^ (3 * K ^ 8 * (3 * K ^ 8) * 2 * Nat.size (objMax n Δ)) := by rw [← pow_mul, Nat.mul_comm (Nat.size _)]
    _ < 2 ^ (3 * K ^ 8 * (3 * K ^ 8) * 2 * Nat.size (objMax n Δ) + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
end RecursionToBound
