-- Prove2me | Theorems.hex_0e.hex_fe.Thm_Noba2021_Bridges_discountedLedgerInfiniteHorizonLimit
-- name    : Noba2021.Bridges.discountedLedgerInfiniteHorizonLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:27.220957+00:00
-- url     : https://prove2.me/theorems/0efeb02f-8cb4-5ba8-a01e-0b9b5df33e22
-- title:
--   Discounted controlled ledger converges to the infinite-horizon occupation identity
-- statement:
--   Let the terminal discounted payoff vanish while cash and discounted occupation converge.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.discountedLedgerInfiniteHorizonLimit (w L R β J : ℝ) (Z Ln Rn Jn : ℕ → ℝ)
    (hZ : Tendsto Z atTop (𝓝 0))
    (hL : Tendsto Ln atTop (𝓝 L)) (hR : Tendsto Rn atTop (𝓝 R))
    (hJ : Tendsto Jn atTop (𝓝 J))
    (h : ∀ᶠ n in atTop, Z n-w+Ln n-β*Rn n=Jn n) :
    L-β*R-w=J := by sorry
