-- Prove2me | solution 2 for QueryMachines.Tower.size_stack
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:53.019601+00:00
-- url     : https://prove2.me/submissions/65d7aae1-770d-4efa-b02c-6b9950ab39e7

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_72.hex_f5.Def_Tower_Defs
import Definitions.hex_fe.hex_27.Def_Tower_Kernel
import Definitions.hex_a5.hex_28.Def_Tower_Runs
set_option autoImplicit false
section
section
open QueryMachines QueryMachines.Tower
open Groundwork
variable {Q A α β : Type} (M : QueryMachine (Q ⊕ α) (A ⊕ β) α β)
theorem solution (s : M.σ) (K : List M.σ) : size (s :: K) = size s + 1 + size K := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
