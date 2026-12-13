-- Prove2me | solution 2 for DirectedMap.coe_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:24.305478+00:00
-- url     : https://prove2.me/submissions/12e9e7bf-c483-461c-aed7-ba06937dfd28

import Mathlib
import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
theorem solution (f : D(β, γ)) (g : D(α, β)) : ⇑(f.comp g) = f ∘ g := by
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
  | (try unfold f.comp; first | rfl | simp_all | ring | omega | grind | aesop)
