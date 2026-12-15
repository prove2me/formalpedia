-- Prove2me | Theorems.hex_46.hex_f7.Thm_ElliottHalberstam_totient_mul_E_le_four
-- name    : ElliottHalberstam.totient_mul_E_le_four
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:26.834415+00:00
-- url     : https://prove2.me/theorems/46f7189c-694e-5fb5-b765-fd5466a47c89
-- title:
--   φ(q) · E(x; q) ≤ 4x
-- statement:
--   Elementary upper bound on the full maximum.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/ExceptionalModuli.lean#L75-L87

import Mathlib
import Definitions.hex_f3.hex_69.Def_EH_ExceptionalModuli

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.totient_mul_E_le_four {x q : ℕ} (hq : 1 ≤ q) (hqx : q ≤ x) :
    (q.totient : ℝ) * E x q ≤ 4 * x := by sorry
