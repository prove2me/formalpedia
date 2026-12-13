-- Prove2me | solution 2 for DirectedMap.coe_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:23.533485+00:00
-- url     : https://prove2.me/submissions/7d968846-55fb-4614-8a1c-6fb77a0c908a

import Mathlib
import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
theorem solution (b : β) : ⇑(const α b) = Function.const α b := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold const; try unfold Function.const; first | rfl | simp_all | ring | omega | grind | aesop)
