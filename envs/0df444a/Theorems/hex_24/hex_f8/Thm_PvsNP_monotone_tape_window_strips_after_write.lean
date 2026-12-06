-- Prove2me | Theorems.hex_24.hex_f8.Thm_PvsNP_monotone_tape_window_strips_after_write
-- name    : PvsNP.monotone_tape_window_strips_after_write
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:25:47.132925+00:00
-- url     : https://prove2.me/theorems/24f8a6c0-b384-5e7c-95e0-8b2c2961dc00
-- title:
--   A monotone work-tape window has fresh incoming and permanent outgoing cells
-- statement:
--   At every time a moving work head lies within a fixed radius of a nondecreasing center. Its writes occur at its current head address. After a step, any cell strictly beyond the previous right edge keeps its initial value. Every cell strictly left of the new left edge keeps its value at that step for the rest of the execution.
-- source:
--   Spatial locality of single-head writes and a monotone reference window.

import Mathlib

theorem PvsNP.monotone_tape_window_strips_after_write {Symbol : Type} (initial : ℤ → Symbol)
    (head center : ℕ → ℤ) (letter : ℕ → Option Symbol) (radius : ℤ)
    (monotone : Monotone center)
    (lo : ∀ t, center t - radius ≤ head t) (hi : ∀ t, head t ≤ center t + radius)
    (t : ℕ) :
    let content := fun u => (List.range u).foldl (fun store j =>
      match letter j with
      | none => store
      | some value => Function.update store (head j) value) initial
    (∀ a, center t + radius < a → content (t + 1) a = initial a) ∧
    (∀ a < center (t + 1) - radius, ∀ u ≥ t + 1, content u a = content (t + 1) a) := by sorry
