-- Prove2me | solution 1 for VariableBound.Net.Basic.kind_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T02:23:55.407043+00:00
-- url     : https://prove2.me/submissions/a737fc01-f2b4-4c00-92a7-0f3fa80d51ce

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_84.hex_64.Def_VariableBound_Net_Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Finset.Card
import Definitions.hex_23.hex_47.Def_VariableBound_Net_Basic
import Theorems.hex_ee.hex_e6.Thm_VariableBound_Net_Basic_kind_lt
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open VariableBound VariableBound.Net VariableBound.Net.Basic
open Groundwork Groundwork.Prog PaddedDescent.F
open PaddedDescent.F.Mark (Cl qv vio WfL occ)
variable {k g n : ℕ} {D : Dat}
namespace VariableBound.Net.Basic
theorem _root_.solution {o : ℕ} (h : o < (objs D).length) : (obAt D o).1 = 0 ∨ (obAt D o).1 = 1 := by
  have := kind_lt h; omega
end VariableBound.Net.Basic
