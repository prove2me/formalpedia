-- Prove2me | Theorems.hex_21.hex_9b.Thm_Groundwork_SatNet_sum_out_le
-- name    : Groundwork.SatNet.sum_out_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:21:39.482029+00:00
-- url     : https://prove2.me/theorems/219bed81-b3f5-427d-9046-49b5302ac877
-- title:
--   Sat Net: sum out le
-- statement:
--   The equalities that leave cluster `a` forwards.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Math/SatNet.lean#L391-L404
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Math/SatNet.lean#L391-L404

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ea.hex_61.Def_ThreeSatStatement
import Definitions.hex_1b.hex_7a.Def_Groundwork_Net_Defs
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
set_option autoImplicit false
section
open Groundwork Groundwork.SatNet
open Finset
variable {V : Type}
variable [DecidableEq V]
variable {φ : List (List (V × Bool))} {g μ k : ℕ}

theorem Groundwork.SatNet.sum_out_le (a : Fin g) : ∑ b, #{s : Sl μ k | Out φ a b s} ≤ #{s : Sl μ k | lit φ (a, s) ≠ none} := by sorry
