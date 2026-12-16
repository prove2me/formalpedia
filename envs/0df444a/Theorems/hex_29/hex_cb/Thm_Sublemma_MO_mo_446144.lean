-- Prove2me | Theorems.hex_29.hex_cb.Thm_Sublemma_MO_mo_446144
-- name    : Sublemma.MO.mo_446144
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:43.819429+00:00
-- url     : https://prove2.me/theorems/29cbb8b7-080f-5107-8635-7b6e59d5fd26
-- title:
--   The pointwise sum of two ring norms
-- statement:
--   Let $f$ and $g$ be nonnegative real-valued functions on a ring, each vanishing exactly at zero, subadditive under addition and submultiplicative under multiplication. Then their pointwise sum has the same four properties.
-- source:
--   https://mathoverflow.net/questions/446144

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_446144 : ∀ (R : Type*) [Ring R] (f g : R → ℝ),
    let IsRingNorm (N : R → ℝ) : Prop :=
      (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
      (∀ x y, N (x + y) ≤ N x + N y) ∧ (∀ x y, N (x * y) ≤ N x * N y)
    IsRingNorm f → IsRingNorm g →
    IsRingNorm (fun x => f x + g x) := by sorry
end Sublemma.MO
