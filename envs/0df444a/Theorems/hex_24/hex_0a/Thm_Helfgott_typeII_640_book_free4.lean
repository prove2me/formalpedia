-- Prove2me | Theorems.hex_24.hex_0a.Thm_Helfgott_typeII_640_book_free4
-- name    : Helfgott.typeII_640_book_free4
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T16:40:08.432471+00:00
-- url     : https://prove2.me/theorems/240a0e19-5e49-588c-9afe-2777faeb7e57
-- title:
--   Helfgott.typeII_640_book (gamma-free clone)
-- statement:
--   Gamma-safe clone of Helfgott.typeII_640_book. The statement is unchanged; only the non-gamma numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated gamma-free clone of Helfgott.typeII_640_book

import Mathlib
import Definitions.hex_fd.hex_6c.Def_V2T30_TIIDefs
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
import Definitions.hex_53.hex_b6.Def_TGRZ_TG17b_Zeta3
open Real

namespace Helfgott

theorem typeII_640_book_free4 {α x δ Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hδQ : |δ / x| ≤ 1 / (q * Q)) (hδ8 : 8 ≤ |δ|) (hx : 0 < x)
    (hQx : x ≤ Q ^ 2) {U V : ℕ} (hU : 1 ≤ U) (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U)
    (hcV : |δ| * q * (1 + x / (2 * U * Q)) / 4 * rexp 1 ≤ V) :
    let c := |δ| * q * (1 + x / (2 * U * Q)) / 4
    ‖typeIIbook α x U V‖ ≤
      2 * x / √(|δ| * Nat.totient q) * √((Real.log (x / (U * V)) + Real.log c *
        (Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c)))) *
        (0.60428 * Real.log (x / (U * V)) + 0.0924 + 8 * TernaryGoldbach.MinorArcs.zeta3 * √(x / V) / U)) +
      4 * √(TernaryGoldbach.MinorArcs.kap1 x U V * q * x / (2 * Nat.totient q)) *
        (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      8 * 1.4262 * x * √(TernaryGoldbach.MinorArcs.kap1 x U V * (1 / 2 + 1 / U)) / √V := by sorry

end Helfgott
