-- Prove2me | Theorems.hex_3d.hex_2f.Thm_Kloosterman_kloosterman_unit_eq
-- name    : Kloosterman.kloosterman_unit_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:18:37.214471+00:00
-- url     : https://prove2.me/theorems/3d2fae87-f41d-5924-b72b-833bb492ccd0
-- title:
--   K(u, b) = K(1, b u) for a unit u
-- statement:
--   `K(u, b) = K(1, b u)` for a unit `u`.
--
--   _Role:_ part of a Lean development of Kloosterman sums K(a, b; q) = Σ_{x ∈ (ℤ/q)ˣ} e((ax + bx⁻¹)/q): elementary properties, the second and fourth moments, and Kloosterman's 1926 bound |K(a, b; p)| ≤ 2p^{3/4} (Weil's bound 2√p is not proved). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Kloosterman/Kloosterman/Basic.lean#L67-L70

import Mathlib
import Definitions.hex_7b.hex_36.Def_KL_Basic

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.kloosterman_unit_eq (b : ZMod q) (u : (ZMod q)ˣ) :
    kloosterman (u : ZMod q) b = kloosterman 1 (b * (u : ZMod q)) := by sorry
