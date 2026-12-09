-- Prove2me | Theorems.hex_19.hex_49.Thm_Chemla2026_grid_upper_bound
-- name    : Chemla2026.grid_upper_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:56:02.328097+00:00
-- url     : https://prove2.me/theorems/1949c7c7-85ba-5852-841c-0784578cce10
-- title:
--   Theorem 2.1(D): the square-root shortfall bound on a grid
-- statement:
--   In a first-price auction on a grid of step eta with two or more bidders whose values are c_i eta (non-increasing, second-highest value M = c_2 eta >= eta), any joint bid distribution has revenue shortfall at most min{M, h_M(e_1 + e_2) + 2 eta} <= 2 eta + 2 sqrt(M (e_1 + e_2)), where e_1, e_2 are the floor-deviation gains of the two highest-value bidders.
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Theorem 2.1(D)

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

namespace Chemla2026

theorem grid_upper_bound {n : ℕ} (c : Fin (n + 2) → ℕ) (hc : Antitone c) (hc1 : 1 ≤ c 1)
    (η : ℝ) (hη : 0 < η) (μ : Profile c → ℝ) (hμ : IsDist μ) :
    shortfall η μ (c 1) ≤
        min ((c 1 : ℝ) * η) (hM ((c 1 : ℝ) * η) (floorGap η μ 0 (c 1) + floorGap η μ 1 (c 1)) +
          2 * η) ∧
      min ((c 1 : ℝ) * η) (hM ((c 1 : ℝ) * η) (floorGap η μ 0 (c 1) + floorGap η μ 1 (c 1)) +
          2 * η) ≤
        2 * η + 2 * Real.sqrt ((c 1 : ℝ) * η * (floorGap η μ 0 (c 1) + floorGap η μ 1 (c 1))) := by sorry

end Chemla2026
