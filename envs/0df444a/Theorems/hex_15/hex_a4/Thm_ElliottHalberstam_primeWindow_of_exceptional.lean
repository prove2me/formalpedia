-- Prove2me | Theorems.hex_15.hex_a4.Thm_ElliottHalberstam_primeWindow_of_exceptional
-- name    : ElliottHalberstam.primeWindow_of_exceptional
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:43.672583+00:00
-- url     : https://prove2.me/theorems/15a498fa-3b53-5704-b079-c74fa7cb65d9
-- title:
--   The window estimate follows from control on the exceptional moduli only
-- statement:
--   The window estimate follows from control on the exceptional moduli only.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/ExceptionalModuli.lean#L115-L125

import Mathlib
import Definitions.hex_f3.hex_69.Def_EH_ExceptionalModuli

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.primeWindow_of_exceptional {σ θ : ℝ} (hθ : θ ≤ 1)
    (h : ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ q ∈ exceptionalModuli σ θ A x, E x q ≤ C * x / Real.log x ^ A) :
    PrimeWindowBound σ θ := by sorry
