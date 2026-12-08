-- Prove2me | solution 3 for ULHC.MP.isPath_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:30:18.476485+00:00
-- url     : https://prove2.me/submissions/fa735f4c-efc9-402a-8c40-e56ffd52da30

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath
set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable {src mid tgt : α → Bool} {edge : α → α → Bool} {w : α → ℕ}
theorem solution {x : α} {L : List α} :
    IsPath src mid tgt edge (x :: L) ↔ src x = true ∧ IsTail mid tgt edge x L := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold src; try unfold true; try unfold IsTail; first | tauto | simp_all | grind | aesop)
