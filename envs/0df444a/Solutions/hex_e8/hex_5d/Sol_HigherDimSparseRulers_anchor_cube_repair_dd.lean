-- Prove2me | solution 1 for HigherDimSparseRulers.anchor_cube_repair_dd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:41:17.05859+00:00
-- url     : https://prove2.me/submissions/48901972-06c0-4668-abfa-4192578a5a45

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution (d v l : Nat) (hl : 0 < l)
    (r : Fin d → Nat) (hr : ∀ j, r j < v) :
    ∃ (q w : Fin d → Nat),
      (∀ j, q j ≤ v / l) ∧
      (∀ j, w j < l) ∧
      (∀ j, q j * l ≤ v - 1) ∧
      (∀ j, w j + r j = v - 1 - q j * l) := by
  refine ⟨fun j => (v - 1 - r j) / l, fun j => (v - 1 - r j) % l, ?_, ?_, ?_, ?_⟩
  · intro j
    exact Nat.div_le_div_right (by have := hr j; omega)
  · intro j
    exact Nat.mod_lt _ hl
  · intro j
    dsimp only
    have h1 := Nat.div_mul_le_self (v - 1 - r j) l
    have := hr j
    omega
  · intro j
    dsimp only
    have hdiv := Nat.div_add_mod (v - 1 - r j) l
    have := hr j
    rw [Nat.mul_comm] at hdiv
    omega
