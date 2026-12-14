-- Prove2me | solution 2 for Groundwork.Host.withIO_none
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:33.42885+00:00
-- url     : https://prove2.me/submissions/63c8a896-8c75-4a6a-a056-6acff4798294

import Mathlib
/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_5d.hex_7a.Def_ToTuring_Machine_Lift
import Definitions.hex_bc.hex_a8.Def_ToTuring_PolyT
import Definitions.hex_78.hex_27.Def_ToTuring_EncLemmas
import Definitions.hex_3b.hex_62.Def_ToTuring_Machine_Host
set_option autoImplicit false
section
section
open Groundwork
open TM Turing
open Groundwork.Host
theorem solution (W : List Bool) (S : Stk → List Sym) : withIO W S none = W := by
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
  | (try unfold withIO; try unfold none; first | rfl | ring | abel | norm_num | simp_all | grind)
