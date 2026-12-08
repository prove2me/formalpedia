-- Prove2me | solution 3 for CircuitLowerBound.SmallFacts.length_n15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:32:53.391763+00:00
-- url     : https://prove2.me/submissions/88d45486-8185-47b3-ac6d-9a9d80359457

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_96.hex_55.Def_CircuitLowerBound_Interfaces
import Mathlib.Tactic
import Definitions.hex_8e.hex_21.Def_CircuitLowerBound_Small
set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Groundwork
open CircuitLowerBound.SmallFacts
theorem solution (c : TCl) : (n15 c).length = 15 := by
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
  | (try unfold length; first | rfl | ring | abel | norm_num | simp_all | grind)
