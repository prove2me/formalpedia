-- Prove2me | solution 3 for QueryMachines.Tower.size_stack
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:04.57968+00:00
-- url     : https://prove2.me/submissions/531bb43a-0d3d-46a3-86ec-a8c78e9176ab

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold size; first | rfl | ring | abel | norm_num | simp_all | grind)
