-- Prove2me | Theorems.hex_32.hex_46.Thm_Kloosterman_kloosterman_zero_zero
-- name    : Kloosterman.kloosterman_zero_zero
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:18:36.807314+00:00
-- url     : https://prove2.me/theorems/32460ce1-30df-5a14-8349-0b67d4cb0f8b
-- title:
--   K(0, 0; q) = φ(q)
-- statement:
--   `K(0, 0; q) = φ(q)`.
--
--   _Role:_ part of a Lean development of Kloosterman sums K(a, b; q) = Σ_{x ∈ (ℤ/q)ˣ} e((ax + bx⁻¹)/q): elementary properties, the second and fourth moments, and Kloosterman's 1926 bound |K(a, b; p)| ≤ 2p^{3/4} (Weil's bound 2√p is not proved). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Kloosterman/Kloosterman/Basic.lean#L98-L100

import Mathlib
import Definitions.hex_7b.hex_36.Def_KL_Basic

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.kloosterman_zero_zero : kloosterman (0 : ZMod q) 0 = q.totient := by sorry
