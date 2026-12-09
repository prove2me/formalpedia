-- Prove2me | Theorems.hex_24.hex_e4.Thm_Noba2021_Bridges_barrierJumpCashExactCancellation
-- name    : Noba2021.Bridges.barrierJumpCashExactCancellation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:20:30.017807+00:00
-- url     : https://prove2.me/theorems/24e484ff-feed-544e-9137-f2b2cec418a6
-- title:
--   Exact generator-ledger cancellation at a barrier cash jump
-- statement:
--   Upper dividends and lower injections move in the candidate payoff’s corresponding affine regions, so each actual atom cancels exactly.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.barrierJumpCashExactCancellation (w : ℝ → ℝ) (a b β y l r : ℝ)
    (hab : a≤b) (hl : 0≤l) (hr : 0≤r) (hSep : l=0 ∨ r=0)
    (hL : 0<l → y=b) (hR : 0<r → y=0)
    (hUpper : ∀ z≥a, w z=w a+(z-a))
    (hLower : ∀ z≤0, w z=w 0+β*z) :
    w y-w (y+l-r)+l-β*r=0 := by sorry
