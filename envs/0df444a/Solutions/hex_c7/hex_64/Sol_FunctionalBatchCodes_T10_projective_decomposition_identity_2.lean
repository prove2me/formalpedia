-- Prove2me | solution 2 for FunctionalBatchCodes.T10_projective_decomposition_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:18:55.87521+00:00
-- url     : https://prove2.me/submissions/9a62ee1e-3d77-44cc-882c-ae9c9b306a92

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (q s : Nat) :
    projCount q (s + 1) = powQ q s + projCount q s := by
  induction s with
  | zero => simp [projCount, powQ]
  | succ n ih =>
    have e1 : projCount q (n + 1 + 1) = q * projCount q (n + 1) + 1 := rfl
    have e2 : powQ q (n + 1) = q * powQ q n := rfl
    have e3 : projCount q (n + 1) = q * projCount q n + 1 := rfl
    calc projCount q (n + 1 + 1) = q * projCount q (n + 1) + 1 := e1
      _ = q * (powQ q n + projCount q n) + 1 := by rw [← ih]
      _ = q * powQ q n + (q * projCount q n + 1) := by ring
      _ = powQ q (n + 1) + projCount q (n + 1) := by rw [e2, ← e3]
