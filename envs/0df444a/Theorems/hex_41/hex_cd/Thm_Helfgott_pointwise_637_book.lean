-- Prove2me | Theorems.hex_41.hex_cd.Thm_Helfgott_pointwise_637_book
-- name    : Helfgott.pointwise_637_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T02:50:37.861655+00:00
-- url     : https://prove2.me/theorems/41cd50e8-5fe0-5653-a3d0-069211d7d40b
-- title:
--   Helfgott.pointwise_637_book
-- statement:
--   The pointwise inequality behind [H, (6.20)-(6.37)]: the majorant G(W) dominates √S₁(√S₂+√S₃)/W for every W in [V,x/U], in the range V ≥ 2eq.

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2

open Real MeasureTheory

namespace Helfgott

theorem pointwise_637_book {α x Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hQ : 3.5 * (x / U) ≤ Q) (hqV : 2 * rexp 1 * q ≤ V) {β : ℝ} (hβ : 0 < β)
    {W : ℝ} (hW : W ∈ Set.Icc (V : ℝ) (x / U)) :
    √(TernaryGoldbach.MinorArcs.S1 x U W) *
      (√(TernaryGoldbach.MinorArcs.S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
      √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤
      W * TernaryGoldbach.MinorArcs.G637 x U V q β W := by sorry

end Helfgott
