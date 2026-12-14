-- Prove2me | Theorems.hex_24.hex_15.Thm_Kakeya_sin_pi_div_fin_ne
-- name    : Kakeya.sin_pi_div_fin_ne
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:43:17.451253+00:00
-- url     : https://prove2.me/theorems/24159ef8-2844-514d-b396-ec59051e3b0c
-- title:
--   sin pi div fin ne — For two distinct directions of the regular `N`-gon, the angle is not a multiple of `π`
-- statement:
--   For two distinct directions of the regular `N`-gon, the angle is not a multiple of `π`.
--
--   **Formalization Note** This is the `Kakeya.sin_pi_div_fin_ne` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/Angle.lean`, lines 64–93. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib


open MeasureTheory Set

lemma Kakeya.sin_pi_div_fin_ne {N : ℕ} (hN : 0 < N) {i j : Fin N} (hij : i ≠ j) :
    Real.sin (Real.pi * ((j : ℝ) - (i : ℝ)) / N) ≠ 0 := by sorry
