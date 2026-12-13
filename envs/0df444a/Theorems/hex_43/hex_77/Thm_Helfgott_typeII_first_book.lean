-- Prove2me | Theorems.hex_43.hex_77.Thm_Helfgott_typeII_first_book
-- name    : Helfgott.typeII_first_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T10:14:51.280114+00:00
-- url     : https://prove2.me/theorems/4377ca88-59f9-59c2-8cec-118bd3287d27
-- title:
--   [H,(6.63)] Type II first-choice estimate
-- statement:
--   Type II estimate of the first-choice Vaughan decomposition [H, §6.4]: under the same hypotheses,
--   $$\|S_{II}\|\le\frac{T^3}{\sqrt{\delta_0\varphi(q)}}\sqrt{C_{T,\delta_0q}(\log(\delta_0q)+0.002)+\tfrac12\log(4\delta_0q)}\sqrt{0.30214\log(\delta_0q)+0.7468}+3.2\,T^2\sqrt T.$$
-- source:
--   calr3/ternary-goldbach, MinorArcs/FirstChoiceTypeII.lean, typeII_first

import Mathlib
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_eb.hex_fd.Def_TGRZ_Cxtbook
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem typeII_first_book {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : ∃ k : ℤ, 2 * α = (a : ℝ) / (q : ℝ) + δ / (T ^ 3) + k)
    (hδQ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2) (hqT : (q : ℝ) ≤ T / 6) :
    ‖typeIIbook α (T ^ 3) (U1book T (delta0book δ * q)) (V1book T)‖ ≤
      T ^ 3 / √(delta0book δ * Nat.totient q) *
          (√(Cxtbook T (delta0book δ * q) * (Real.log (delta0book δ * q) + 0.002) +
              Real.log (4 * (delta0book δ * q)) / 2) *
            √(0.30214 * Real.log (delta0book δ * q) + 0.7468)) +
        3.2 * (T ^ 2 * √T) := by sorry

end Helfgott
