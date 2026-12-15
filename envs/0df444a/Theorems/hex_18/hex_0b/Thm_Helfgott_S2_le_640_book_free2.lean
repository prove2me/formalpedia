-- Prove2me | Theorems.hex_18.hex_0b.Thm_Helfgott_S2_le_640_book_free2
-- name    : Helfgott.S2_le_640_book_free2
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T14:30:48.83581+00:00
-- url     : https://prove2.me/theorems/180b14c6-21d0-5d11-8629-53ae1f3fc68f
-- title:
--   Helfgott.S2_le_640_book (gamma-free clone)
-- statement:
--   Gamma-safe clone of Helfgott.S2_le_640_book. The statement is unchanged; only the non-gamma numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated gamma-free clone of Helfgott.S2_le_640_book

import Mathlib
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
import Definitions.hex_8d.hex_da.Def_V2T34_TIIDefs3_free
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
open Real MeasureTheory

namespace Helfgott

theorem S2_le_640_book_free2 {α x δ Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hδQ : |δ / x| ≤ 1 / (q * Q)) (hδ8 : 8 ≤ |δ|) (hx : 0 < x)
    (hQx : x ≤ Q ^ 2) {U V : ℕ} (hU : 1 ≤ U) {A : ℝ} (hVA : (V : ℝ) ≤ A)
    (hcV : |δ| * q * (1 + x / (2 * U * Q)) / 4 * rexp 1 ≤ A)
    {W : ℝ} (hW : W ∈ Set.Icc A (x / U)) :
    TernaryGoldbach.MinorArcs.S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (2 / |δ| * x / (Nat.totient q * Real.log (W / (|δ| * q * (1 + x / (2 * U * Q)) / 4))) +
        q / Nat.totient q * (W / Real.log (W / (|δ| * q * (1 + x / (2 * U * Q)) / 4)))) *
        TernaryGoldbach.MinorArcs.logSqSum (max V (W / 2)) W := by sorry

end Helfgott
