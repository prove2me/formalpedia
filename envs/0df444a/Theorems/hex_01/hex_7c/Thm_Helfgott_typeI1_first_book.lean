-- Prove2me | Theorems.hex_01.hex_7c.Thm_Helfgott_typeI1_first_book
-- name    : Helfgott.typeI1_first_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T10:14:52.258878+00:00
-- url     : https://prove2.me/theorems/017c1242-561d-5514-b4f5-8119a3d0763e
-- title:
--   [H,(6.63)] Type I first-choice estimate (logarithmic Type I sum)
-- statement:
--   Type I estimate of the first-choice Vaughan decomposition [H, §6.3]: for $T\ge 6\cdot10^6$, $2\alpha\equiv a/q+\delta/T^3\pmod1$ with $(a,q)=1$, $q\le\tfrac34T^2$, $|\delta|/T^3\le 1/(q\tfrac34T^2)$ and $q\le T/6$,
--   $$\|S_{I,1}\|\le 3.8\frac{2T^3}{\delta_0\varphi(q)}+(\log(\delta_0q)+2.96)\frac{2T^3}{\delta_0q}+0.014\,T^2\sqrt T.$$
-- source:
--   calr3/ternary-goldbach, MinorArcs/FirstChoiceTypeI1.lean, typeI1_first

import Mathlib
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_eb.hex_fd.Def_TGRZ_Cxtbook
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem typeI1_first_book {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : ∃ k : ℤ, 2 * α = (a : ℝ) / (q : ℝ) + δ / (T ^ 3) + k)
    (hδQ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2) (hqT : (q : ℝ) ≤ T / 6) :
    ‖typeILog α (T ^ 3) (U1book T (delta0book δ * q))‖ ≤
      3.8 * (2 * T ^ 3 / (delta0book δ * Nat.totient q)) +
        (Real.log (delta0book δ * q) + 2.96) * (2 * T ^ 3 / (delta0book δ * q)) + 0.014 * (T ^ 2 * √T) := by sorry

end Helfgott
