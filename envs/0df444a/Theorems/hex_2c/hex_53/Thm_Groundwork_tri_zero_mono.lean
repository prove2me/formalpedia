-- Prove2me | Theorems.hex_2c.hex_53.Thm_Groundwork_tri_zero_mono
-- name    : Groundwork.tri_zero_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:55:43.230514+00:00
-- url     : https://prove2.me/theorems/2c532985-03f4-4a69-96bd-94ef72c9b24f
-- title:
--   Groundwork: tri zero mono
-- statement:
--   The Groundwork construction uses the tri zero mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Chunks.lean#L331-L333
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Chunks.lean#L331-L333

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_1b.hex_7a.Def_Groundwork_Net_Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_c5.hex_aa.Def_StepMachines_Prog_Chunks
set_option autoImplicit false
section
open Groundwork
open Finset

theorem Groundwork.tri_zero_mono {b b' : ℕ} (h : b ≤ b') : tri 0 b ≤ tri 0 b' := by sorry
