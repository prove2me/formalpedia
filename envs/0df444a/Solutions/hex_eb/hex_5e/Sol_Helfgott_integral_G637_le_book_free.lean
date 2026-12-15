-- Prove2me | solution 1 for Helfgott.integral_G637_le_book_free
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-15T12:18:32.087931+00:00
-- url     : https://prove2.me/submissions/c942d051-3ef9-4d64-a452-72bc964d6b75

import Mathlib
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
import Definitions.hex_5a.hex_64.Def_V2T37b_G637Integral_free
open Real MeasureTheory

theorem solution {x : ℝ} (hx : 0 < x) {U V : ℕ} {q : ℕ} (hq : 1 ≤ q) (hU : 1 ≤ U)
    (hV : 0 < (V : ℝ)) (hVU : (V : ℝ) ≤ x / U) (hqV : 2 * rexp 1 * q ≤ V) {β : ℝ} (hβ : 0 < β) :
    IntervalIntegrable (TernaryGoldbach.MinorArcs.G637 x U V q β) volume V (x / U) ∧
    ∫ W in (V : ℝ)..x / U, TernaryGoldbach.MinorArcs.G637 x U V q β W ≤
      x / √(8 * Nat.totient q) * β / 2 * (Real.log (x / (U * V)) + Real.log (2 * q) *
        (Real.log (Real.log (x / U / (2 * q))) - Real.log (Real.log (V / (2 * q))))) +
      x / √(8 * Nat.totient q) / (2 * β) *
        (0.15107 * Real.log (x / (U * V)) + 0.0231 +
          2 * TernaryGoldbach.MinorArcs.zeta3 * √(x / V) / U) +
      √(TernaryGoldbach.MinorArcs.kap1 x U V * q * x / (2 * Nat.totient q)) *
        (2 * √(x / U) + √(Real.log (2 * q)) *
        (2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))))) +
      1.4262 * x * √(TernaryGoldbach.MinorArcs.kap1 x U V * (1 / 2 + 1 / U)) * (2 / √V) :=
  TernaryGoldbach.MinorArcs.integral_G637_le hx hq hU hV hVU hqV hβ
