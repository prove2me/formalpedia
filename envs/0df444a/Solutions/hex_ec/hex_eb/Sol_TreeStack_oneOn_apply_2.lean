-- Prove2me | solution 2 for TreeStack.oneOn_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:31.941487+00:00
-- url     : https://prove2.me/submissions/fbc56790-463c-4ff9-af0c-0cc5dd2138f2

import Mathlib
import Definitions.hex_5c.hex_a5.Def_TreeStack_Basic
import Definitions.hex_dc.hex_4c.Def_TreeStack_PebblingMove
set_option autoImplicit false
open TreeStack
theorem solution {V : Type*} [DecidableEq V] (s : Finset V) (v : V) :
    oneOn s v = if v ∈ s then 1 else 0 := by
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
  | (try unfold oneOn; first | rfl | simp_all | ring | omega | grind | aesop)
