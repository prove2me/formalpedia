-- Prove2me | solution 3 for Eight.Width.splitClause_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:09:46.758984+00:00
-- url     : https://prove2.me/submissions/8d0caf9c-89ea-4155-a932-2140d2805cf7

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3f.hex_5a.Def_Eight_Cor_WidthDefs
import Mathlib.Tactic
import Definitions.hex_4c.hex_46.Def_Eight_Cor_Width
set_option autoImplicit false
section
section
open Eight Eight.Width
open Sat3 (Lit CNF)
variable {V : Type}
theorem solution (y : V) (ys : List V) (l₁ l₂ l₃ l₄ : V × Bool) (r : List (V × Bool)) :
    splitClause (y :: ys) (l₁ :: l₂ :: l₃ :: l₄ :: r) = forced y l₁ l₂ ++ splitClause ys ((y, true) :: l₃ :: l₄ :: r) := by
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
