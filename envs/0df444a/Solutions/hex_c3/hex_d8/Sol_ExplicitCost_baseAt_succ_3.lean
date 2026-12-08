-- Prove2me | solution 3 for ExplicitCost.baseAt_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:37.656756+00:00
-- url     : https://prove2.me/submissions/1e5046ce-5204-47d4-9cfe-8cc9737be840

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8d.hex_4f.Def_CountedRecursion_ChainLabel
import Definitions.hex_8a.hex_26.Def_CountedRecursion_CrudeBounds
import Definitions.hex_84.hex_7c.Def_ClauseBound_Gen_PartA
import Definitions.hex_b6.hex_f6.Def_CountedRecursion_PartAPrinted
import Mathlib.Tactic
import Definitions.hex_56.hex_f5.Def_CountedRecursion_Chain
set_option autoImplicit false
section
section
open ExplicitCost
open Levels.Gen Printed
theorem solution (ρ : ℝ) (c x₀ l lam B j : ℕ) : baseAt ρ c x₀ l lam B (j + 1) = xiAt ρ c x₀ l lam B j := by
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
  | (try unfold baseAt; try unfold lam; try unfold xiAt; first | rfl | omega | ring | norm_num | simp_all | grind)
