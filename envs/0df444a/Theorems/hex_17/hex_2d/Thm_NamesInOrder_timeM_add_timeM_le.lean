-- Prove2me | Theorems.hex_17.hex_2d.Thm_NamesInOrder_timeM_add_timeM_le
-- name    : NamesInOrder.timeM_add_timeM_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:17:18.23911+00:00
-- url     : https://prove2.me/theorems/172da4a4-0979-409a-91bf-67f17cfd23bd
-- title:
--   Names In Order: time M add time M le
-- statement:
--   2^{aX} + 2^{bX} ≤ 2^{(max(a, b) + 1)X}, all rounded down, X = km/√(log m).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/maintheorem/NamesInOrder/Arith.lean#L236-L253
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/maintheorem/NamesInOrder/Arith.lean#L236-L253

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_90.hex_cb.Def_NamesInOrder_Defs
import Definitions.hex_cd.hex_be.Def_MinOfBounds_Arith
import Definitions.hex_d8.hex_3a.Def_PairsToBound_Arith
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_13.hex_b3.Def_VariableBound_Paper_Forms
import Definitions.hex_4c.hex_23.Def_ClauseBound_Alg_End
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_bc.hex_88.Def_NamesInOrder_Arith
set_option autoImplicit false
section
section
open NamesInOrder
open Turing MainTheoremForms VariableBound.Paper MinOfBounds PairsToBound
open Sat3 (CNF)

theorem NamesInOrder.timeM_add_timeM_le (a b : ℕ) {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) : timeM a k m + timeM b k m ≤ timeM (max a b + 1) k m := by sorry
