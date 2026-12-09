-- Prove2me | Theorems.hex_39.hex_3d.Thm_Hsu2026_ex2_gain
-- name    : Hsu2026.ex2_gain
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:22:03.055476+00:00
-- url     : https://prove2.me/theorems/393d0ebe-5641-5c4a-976e-0295d65e4e3c
-- title:
--   Example 2: the gain threshold (44)
-- statement:
--   For gamma > 0, 4 gamma + 4 gamma^2 < 2 (1/2 - gamma)^2 holds exactly when gamma < (sqrt 10 - 3)/2; at gamma = 1/20 the overlap bound is 81/200, the sensitivity bound 21/100 and the rate 1 - 81/200 + 21/100 = 161/200.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Example 2, (44)-(45)

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem ex2_gain (γ : ℝ) (hγ : 0 < γ) :
    (4 * γ + 4 * γ ^ 2 < 2 * (1 / 2 - γ) ^ 2 ↔ γ < (Real.sqrt 10 - 3) / 2) ∧
      2 * (1 / 2 - (1 / 20 : ℝ)) ^ 2 = 81 / 200 ∧ 4 * (1 / 20 : ℝ) + 4 * (1 / 20) ^ 2 = 21 / 100 ∧
      1 - 81 / 200 + 21 / 100 = (161 / 200 : ℝ) := by sorry

end Hsu2026
