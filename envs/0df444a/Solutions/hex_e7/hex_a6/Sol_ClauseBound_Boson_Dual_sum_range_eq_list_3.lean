-- Prove2me | solution 3 for ClauseBound.Boson.Dual.sum_range_eq_list
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:33:29.63849+00:00
-- url     : https://prove2.me/submissions/0f35b599-1378-40cf-bead-bf975a553ca5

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold range; try unfold List.range; try unfold map; first | rfl | omega | ring | norm_num | simp_all | grind)
