-- Prove2me | Theorems.hex_1e.hex_c8.Thm_Noba2021_Bridges_clippedQuadraticCashIdentity
-- name    : Noba2021.Bridges.clippedQuadraticCashIdentity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:29:53.814536+00:00
-- url     : https://prove2.me/theorems/1ec8f3e7-a3da-5f62-a08c-b66de9f239dc
-- title:
--   Clipped quadratic potential and single-step payments
-- statement:
--   Reflection adds a known multiple of the cash adjustment to the affine continuation of the quadratic potential.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open Set
set_option autoImplicit false

theorem Noba2021.Bridges.clippedQuadraticCashIdentity (a : ℝ) (ha : 0 < a) :
    let F (u : ℝ) := if u < 0 then a*u else if a < u then a*(a-u) else u*(a-u)
    let C (u : ℝ) := min a (max 0 u)
    let L (u : ℝ) := max 0 (u-a)
    let R (u : ℝ) := max 0 (-u)
    (∀ u, F (C u) = F u + a*(L u+R u)) ∧
    (∀ x ∈ Icc 0 a, ∀ z, F x+(a-2*x)*z-min (z^2) (2*a*|z|) ≤ F (x+z)) ∧
    (∀ x ∈ Icc 0 a, 0 ≤ F x ∧ F x ≤ a^2/4) := by sorry
