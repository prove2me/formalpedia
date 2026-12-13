-- Prove2me | Theorems.hex_32.hex_35.Thm_TernaryGoldbach_MinorArcs_typeII_b_book
-- name    : TernaryGoldbach.MinorArcs.typeII_b_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-13T15:51:34.627944+00:00
-- url     : https://prove2.me/theorems/32352163-0183-517b-b2ba-831bae118aab
-- title:
--   Type II main bound, b subcase (book node)
-- statement:
--   Core Type II main bound for the b subcase. For $T \ge 6\cdot 10^6$ with
--   $2\alpha = a/q + \delta/T^3 + k$ (mod 1), $q \le T^2/349$, $|\delta/T^3| \le 1/(q Q_2(T))$,
--   $q \le T/6$, $|\delta| > 8$, and $8\cdot(T/6) < |\delta| q$, the Type II exponential sum satisfies
--   $$\|S_{II}\| \le \bigl(\sqrt{12\,F_0(L)\,X_0^b(L)\,B_0^b(L)} + \mathrm{SEC}^b(L)\bigr)\,T^{5/2},\qquad L=\log T.$$
--   This is the b case of the Type II estimate (main analytic bound, before the numeric inequality).
-- source:
--   https://github.com/calr3/ternary-goldbach

import Mathlib
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_60.hex_36.Def_TG10_TypeI
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Definitions.hex_3d.hex_61.Def_TG2_Circle
import Definitions.hex_56.hex_ba.Def_TG30d
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs
theorem typeII_b_book {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : (q : ℝ) ≤ T / 6) (hδ8 : 8 < |δ|) (hδq : 8 * (T / 6) < |δ| * q) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      (√(12 * a1F0 (Real.log T) * bX0 (Real.log T) * bB0 (Real.log T)) + bSEC (Real.log T)) * (T ^ 2 * √T) := by sorry
end TernaryGoldbach.MinorArcs
