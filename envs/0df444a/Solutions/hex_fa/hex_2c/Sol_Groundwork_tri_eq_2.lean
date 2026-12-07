-- Prove2me | solution 2 for Groundwork.tri_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:10:29.987482+00:00
-- url     : https://prove2.me/submissions/4dd11b23-0e52-46c2-8168-599b9c34a8de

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
theorem solution (a b : ℕ) : tri a b = tri 0 b + a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
