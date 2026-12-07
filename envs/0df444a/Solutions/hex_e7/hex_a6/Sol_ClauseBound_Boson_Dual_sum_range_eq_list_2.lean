-- Prove2me | solution 2 for ClauseBound.Boson.Dual.sum_range_eq_list
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:43.226355+00:00
-- url     : https://prove2.me/submissions/f0894bd4-01bb-4cbc-aa97-ee8cd236b0e1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c2.hex_dd.Def_ClauseBound_Boson_Defs2
import Definitions.hex_62.hex_2b.Def_ClauseBound_Boson_Scalars
import Definitions.hex_13.hex_45.Def_ClauseBound_Boson_Dual
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Boson ClauseBound.Boson.Dual
open Finset
theorem solution (F : ℕ → ℤ) (n : ℕ) : ∑ p ∈ range n, F p = ((List.range n).map F).sum := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
