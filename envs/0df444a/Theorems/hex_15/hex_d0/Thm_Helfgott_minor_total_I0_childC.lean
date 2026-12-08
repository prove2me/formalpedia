-- Prove2me | Theorems.hex_15.hex_d0.Thm_Helfgott_minor_total_I0_childC
-- name    : Helfgott.minor_total_I0_childC
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T16:24:55.561671+00:00
-- url     : https://prove2.me/theorems/15d0840b-6439-5fb0-88da-b377e9cc7a35
-- title:
--   Numeric margin for the I0_ge assembly (I0_ge step C)
-- statement:
--   The pure numeric margin $8.6294(1+t)\le 8.6296-(1+1/t)\cdot 8.4029\cdot10^{-12}$ with $t=10^{-5}$.
-- source:
--   calr3/ternary-goldbach MinorArcs/MinorTotal.lean I0_ge; numeric step (t=1e-5)

import Mathlib

namespace Helfgott
theorem minor_total_I0_childC :
    (8.6294 : ℝ) * (1 + 1e-5) ≤ (8.6296 : ℝ) - (1 + 1/1e-5) * (8.4029e-12) := by sorry
end Helfgott
