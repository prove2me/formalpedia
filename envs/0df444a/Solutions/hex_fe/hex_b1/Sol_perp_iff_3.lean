-- Prove2me | solution 3 for perp_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:03:54.897481+00:00
-- url     : https://prove2.me/submissions/78e8146f-bda5-4229-9fb5-d56dcbfe280b

import Mathlib
import Definitions.hex_3b.hex_7e.Def_Basic
set_option autoImplicit true
theorem solution {P : Type*} [PartialOrder P] (a b : P) :
    (a ⊥ b) ↔ ¬ a ≤ b ∧ ¬ b ≤ a := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
