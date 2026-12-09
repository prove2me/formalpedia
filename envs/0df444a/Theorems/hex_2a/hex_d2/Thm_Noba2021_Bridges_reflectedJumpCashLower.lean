-- Prove2me | Theorems.hex_2a.hex_d2.Thm_Noba2021_Bridges_reflectedJumpCashLower
-- name    : Noba2021.Bridges.reflectedJumpCashLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:07:19.852619+00:00
-- url     : https://prove2.me/theorems/2ad2739d-10d9-5aec-9ec4-ca1526dae4b1
-- title:
--   Large jumps force immediate barrier cash
-- statement:
--   A jump exceeding the band width forces at least its excess as a dividend or injection.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.reflectedJumpCashLower (Y : ℝ → ℝ) (L R : StieltjesFunction ℝ) (a t ym : ℝ)
    (hY : Tendsto Y (𝓝[<] t) (𝓝 ym))
    (hB : ∀ s, Y s-L s+R s ∈ Icc 0 a) :
    ENNReal.ofReal (Y t-ym-a) ≤ L.measure {t} ∧
      ENNReal.ofReal (ym-Y t-a) ≤ R.measure {t} := by sorry
