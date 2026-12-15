-- Prove2me | Theorems.hex_0f.hex_f3.Thm_Kloosterman_norm_kloosterman_pow_four_le_of_unit
-- name    : Kloosterman.norm_kloosterman_pow_four_le_of_unit
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:18:55.671595+00:00
-- url     : https://prove2.me/theorems/0ff328d1-d88b-57f1-8f03-cd1dbcf7652d
-- title:
--   Kloosterman's bound
-- statement:
--   **Kloosterman's bound**, fourth-power form, for a unit `a`: `|K(a, b; p)|⁴ ≤ 3 p³`.
--
--   _Role:_ part of a Lean development of Kloosterman sums K(a, b; q) = Σ_{x ∈ (ℤ/q)ˣ} e((ax + bx⁻¹)/q): elementary properties, the second and fourth moments, and Kloosterman's 1926 bound |K(a, b; p)| ≤ 2p^{3/4} (Weil's bound 2√p is not proved). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Kloosterman/Kloosterman/Moments.lean#L194-L210

import Mathlib
import Definitions.hex_d1.hex_96.Def_KL_Moments

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
variable {p : ℕ} [Fact p.Prime]

theorem Kloosterman.norm_kloosterman_pow_four_le_of_unit (a : (ZMod p)ˣ) (b : ZMod p) :
    ‖kloosterman (a : ZMod p) b‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by sorry
