-- Prove2me | solution 2 for CircuitLowerBound.SmallFacts.length_n15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:46.993481+00:00
-- url     : https://prove2.me/submissions/dddbc0a8-cffb-4633-a8aa-4d542041fbbc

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
