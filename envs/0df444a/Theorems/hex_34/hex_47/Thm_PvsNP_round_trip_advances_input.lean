-- Prove2me | Theorems.hex_34.hex_47.Thm_PvsNP_round_trip_advances_input
-- name    : PvsNP.round_trip_advances_input
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T23:39:01.333875+00:00
-- url     : https://prove2.me/theorems/3447b58d-876f-4d2f-abcd-ccaba63af3c2
-- title:
--   An end-marker shuttle advances input by twice its width
-- statement:
--   A frame tracks a work head, a one-way input head and a direction bit. Each outward step moves both heads one cell forward until the work head reaches the far marker. Its next step reverses the work direction and starts the return. Each return step still advances the input. Starting at the near marker, a positive-width shuttle takes exactly twice its width to return, advancing the input by that same distance.
-- source:
--   Local transition clock for a unary shuttle used by a single-work-head sampler.

import Lean.Elab.Tactic.Omega
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

theorem PvsNP.round_trip_advances_input (width input : ℕ) (positive : 0 < width)
    (tick : ℕ × ℕ × Bool → ℕ × ℕ × Bool)
    (towardFar : ∀ work pos, work < width → tick (work, pos, false) = (work + 1, pos + 1, false))
    (atFar : ∀ pos, tick (width, pos, false) = (width - 1, pos + 1, true))
    (towardNear : ∀ work pos, 0 < work → tick (work, pos, true) = (work - 1, pos + 1, true)) :
    tick^[2 * width] (0, input, false) = (0, input + 2 * width, true) := by sorry
