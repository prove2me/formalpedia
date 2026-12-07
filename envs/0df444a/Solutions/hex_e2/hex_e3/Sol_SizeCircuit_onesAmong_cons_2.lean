-- Prove2me | solution 2 for SizeCircuit.onesAmong_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:04:17.009533+00:00
-- url     : https://prove2.me/submissions/70173e0f-c9c8-484b-a423-c3aab38f96b9

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_40.hex_dd.Def_SizeCircuit_CircuitDefs
import Mathlib.Tactic
import Definitions.hex_72.hex_ee.Def_SizeCircuit_Addition
set_option autoImplicit false
section
section
open SizeCircuit
open Groundwork CircuitLowerBound CircuitLowerBound.Blocks
theorem solution (v : ℕ → Bool) (x : ℕ) (l : List ℕ) : onesAmong v (x :: l) = (v x).toNat + onesAmong v l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
