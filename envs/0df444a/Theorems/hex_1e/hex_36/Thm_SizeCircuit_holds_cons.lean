-- Prove2me | Theorems.hex_1e.hex_36.Thm_SizeCircuit_holds_cons
-- name    : SizeCircuit.holds_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:22:55.328273+00:00
-- url     : https://prove2.me/theorems/1e36b54d-1089-4ce6-a1dc-aa4234d43b95
-- title:
--   Size Circuit: holds cons
-- statement:
--   A formula with one more clause holds exactly if that clause has a true literal and the rest
--   holds.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/SizeCircuit/General.lean#L38-L39
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/SizeCircuit/General.lean#L38-L39

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8f.hex_d2.Def_SizeCircuit_Defs
import Definitions.hex_54.hex_f4.Def_CircuitLowerBound_Circ_Blocks
import Definitions.hex_82.hex_01.Def_CircuitLowerBound_Circ_Form
import Mathlib.Tactic
import Definitions.hex_9f.hex_4d.Def_SizeCircuit_General
set_option autoImplicit false
section
section
open SizeCircuit
open Groundwork Groundwork.Prog CountKSat CircuitLowerBound CircuitLowerBound.Blocks ENP

theorem SizeCircuit.holds_cons (a : ℕ → Bool) (C : List (ℕ × Bool)) (ψ : Fml) : Holds a (C :: ψ) ↔ (∃ l ∈ C, a l.1 = l.2) ∧ Holds a ψ := by sorry
