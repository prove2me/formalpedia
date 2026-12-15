-- Prove2me | Theorems.hex_06.hex_e2.Thm_Helfgott_typeI2_first_book_free
-- name    : Helfgott.typeI2_first_book_free
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T00:48:38.221105+00:00
-- url     : https://prove2.me/theorems/06e2cf33-cb78-5aa0-94fa-a50ba47cf3b9
-- title:
--   [H,(6.63)] Type I2 first-choice estimate (second Type I sum) (gamma-free numerics clone)
-- statement:
--   Type I$_2$ estimate of the first-choice Vaughan decomposition [H, §6.3]: under the same hypotheses,
--   $$\|S_{I,2}\|\le\frac{2.5106\,T^3}{\sqrt{\delta_0q}}+2.8\frac{2T^3}{\delta_0\varphi(q)}+(15.267\log(\delta_0q)+21.46)\frac{2T^3}{\delta_0q}+0.556\,T^2\sqrt T.$$
--
--   Gamma-compatible clone: identical statement using the gamma-free TypeIDefs2_free module.
-- source:
--   Clone of proved platform node Helfgott.typeI2_first_book with the redundant non-gamma numerics import removed.

import Mathlib
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_eb.hex_fd.Def_TGRZ_Cxtbook
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem typeI2_first_book_free {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : ∃ k : ℤ, 2 * α = (a : ℝ) / (q : ℝ) + δ / (T ^ 3) + k)
    (hδQ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2) (hqT : (q : ℝ) ≤ T / 6) :
    ‖typeI2book α (T ^ 3) (U1book T (delta0book δ * q)) (V1book T)‖ ≤
      2.5106 * (T ^ 3 / √(delta0book δ * q)) + 2.8 * (2 * T ^ 3 / (delta0book δ * Nat.totient q)) +
        (15.267 * Real.log (delta0book δ * q) + 21.46) * (2 * T ^ 3 / (delta0book δ * q)) +
        0.556 * (T ^ 2 * √T) := by sorry

end Helfgott
