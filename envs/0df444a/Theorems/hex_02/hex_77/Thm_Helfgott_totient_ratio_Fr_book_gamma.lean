-- Prove2me | Theorems.hex_02.hex_77.Thm_Helfgott_totient_ratio_Fr_book_gamma
-- name    : Helfgott.totient_ratio_Fr_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-10T01:27:12.914698+00:00
-- url     : https://prove2.me/theorems/02777801-47ab-5519-a20d-00ba3e47032b
-- statement:
--   Corrected version of ``Helfgott.totient_ratio_Fr_book`` using the true Euler--Mascheroni constant.
--
--   For integers $q \ge 1$ and reals $r \ge 670$ with $q \le r$,
--
--   $$\frac{q}{\varphi(q)} \le e^{\gamma}\log\log r + \frac{2.50637}{\log\log r} = \operatorname{FrbookGamma}(r).$$
--
--   The published ``Frbook`` used a 34-digit downward truncation $\gamma_0$ of $\gamma$, making the bound strictly stronger than the Rosser--Schoenfeld pointwise theorem and hence unprovable from it. This node restores the constant $\gamma$ exactly as in calr3/ternary-goldbach ``MinorArcs/GBound.lean``, so the bound follows from the already proved ``Helfgott.div_totient_lt_book`` (Rosser--Schoenfeld Theorem 15).

import Mathlib
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Theorems.hex_4d.hex_4f.Thm_Helfgott_div_totient_lt_book
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem totient_ratio_Fr_book_gamma (q : ℕ) (r : ℝ) (hq : 1 ≤ q) (hr : 670 ≤ r)
    (hqr : (q : ℝ) ≤ r) :
    (q : ℝ) / Nat.totient q ≤ FrbookGamma r := by sorry

end Helfgott
