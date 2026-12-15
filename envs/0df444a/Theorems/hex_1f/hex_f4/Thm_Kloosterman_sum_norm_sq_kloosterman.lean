-- Prove2me | Theorems.hex_1f.hex_f4.Thm_Kloosterman_sum_norm_sq_kloosterman
-- name    : Kloosterman.sum_norm_sq_kloosterman
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:18:41.145301+00:00
-- url     : https://prove2.me/theorems/1ff4372a-3b03-5cef-8c5b-0f0d1e84e366
-- title:
--   The second moment
-- statement:
--   The second moment: `∑_{a, b mod q} |K(a, b; q)|² = q² φ(q)`.
--
--   _Role:_ part of a Lean development of Kloosterman sums K(a, b; q) = Σ_{x ∈ (ℤ/q)ˣ} e((ax + bx⁻¹)/q): elementary properties, the second and fourth moments, and Kloosterman's 1926 bound |K(a, b; p)| ≤ 2p^{3/4} (Weil's bound 2√p is not proved). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Kloosterman/Kloosterman/Moments.lean#L62-L75

import Mathlib
import Definitions.hex_d1.hex_96.Def_KL_Moments

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.sum_norm_sq_kloosterman :
    ∑ ab : ZMod q × ZMod q, ‖kloosterman ab.1 ab.2‖ ^ 2 = (q : ℝ) ^ 2 * q.totient := by sorry
