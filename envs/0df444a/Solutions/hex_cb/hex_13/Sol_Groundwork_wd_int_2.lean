-- Prove2me | solution 2 for Groundwork.wd_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:17:05.738387+00:00
-- url     : https://prove2.me/submissions/18813c39-0eea-4ce3-9e6b-9716dbcc8709

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_16.hex_26.Def_ToTuring_Enc
import Definitions.hex_78.hex_27.Def_ToTuring_EncLemmas
set_option autoImplicit false
section
section
open Groundwork
open TM Enc
variable {α β : Type} [Enc α] [Enc β]
theorem solution (z : ℤ) : wd z = wd (decide (z < 0), z.natAbs) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
