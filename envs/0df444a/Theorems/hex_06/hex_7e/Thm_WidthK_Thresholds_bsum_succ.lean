-- Prove2me | Theorems.hex_06.hex_7e.Thm_WidthK_Thresholds_bsum_succ
-- name    : WidthK.Thresholds.bsum_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T19:43:43.466289+00:00
-- url     : https://prove2.me/theorems/067ed29c-2cad-4d62-baf9-169d492e2a14
-- title:
--   Thresholds: bsum succ
-- statement:
--   Each step of the recursion adds β (i+1) to the sum.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsifyWidthK/Thresholds.lean#L63-L64
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsifyWidthK/Thresholds.lean#L63-L64

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9f.hex_43.Def_SparsifyWidthK_Interfaces
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_07.hex_42.Def_StepMachines_Math_SparsifyCount
import Definitions.hex_07.hex_42.Def_StepMachines_Math_SparsifyCount
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open WidthK WidthK.Thresholds
open Finset

theorem WidthK.Thresholds.bsum_succ (τ i : ℕ) : bsum τ (i + 1) = bsum τ i + beta τ (i + 1) := by sorry
