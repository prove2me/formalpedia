-- Prove2me | solution 2 for perp_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:53.127814+00:00
-- url     : https://prove2.me/submissions/cd19076f-d7ab-4f61-8623-f1e89edb29f7

import Mathlib
import Definitions.hex_3b.hex_7e.Def_Basic
set_option autoImplicit true
theorem solution {P : Type*} [PartialOrder P] (a b : P) :
    (a ⊥ b) ↔ ¬ a ≤ b ∧ ¬ b ≤ a := by 
  first | exact Iff.rfl | rfl | simp
