-- Prove2me | solution 2 for VariableBound.Net.Rank.count_false_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:17.749261+00:00
-- url     : https://prove2.me/submissions/85bb9984-dff0-4944-8c0d-35424b278fc4

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_84.hex_64.Def_VariableBound_Net_Defs
import Definitions.hex_7c.hex_a4.Def_VariableBound_Net_Rank
import Theorems.hex_6c.hex_05.Thm_Groundwork_PolyT_count
attribute [local fun_prop] Groundwork.PolyT.count


set_option autoImplicit false
section
section
open VariableBound VariableBound.Net
open Groundwork Groundwork.Prog
open VariableBound.Net.Rank
theorem solution (x : List Bool) : (false :: x).count true = x.count true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
