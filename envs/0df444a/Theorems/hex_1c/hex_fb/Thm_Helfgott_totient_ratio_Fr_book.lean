-- Prove2me | Theorems.hex_1c.hex_fb.Thm_Helfgott_totient_ratio_Fr_book
-- name    : Helfgott.totient_ratio_Fr_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-09T03:22:37.238065+00:00
-- url     : https://prove2.me/theorems/1cfbab40-e4a8-5fb9-810c-3184bd24c0ac
-- title:
--   [H, Lemma C.2.2]: $q/\varphi(q)\le$ Frbook $r$ for $r\ge\max(3,q)$
-- statement:
--   ## [H, Lemma C.2.2] ([RS62, Thm. 15]) in book notation
--
--   For $q\ge1$ and $r\ge \max(3,q)$,
--   $$\frac{q}{\varphi(q)}<e^{\gamma}\log\log r+\frac{2.50637}{\log\log r}=\ \text{Frbook}(r),$$
--   the right-hand side being the platform constant `Frbook r` (with $e^\gamma$ as a decimal). Used in [H, (11.11)] to replace $q/\varphi(q)$ by $\sqrt{\Fr(r)}$; it needs the Mertens product bound of [RS62] (i.e. `Fact PlattGRH` in the formalisation).
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/Prelim/MertensProduct.lean`, theorem `div_totient_lt`.
-- source:
--   calr3/ternary-goldbach TernaryGoldbach/Prelim/MertensProduct.lean div_totient_lt

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem totient_ratio_Fr_book (q : ℕ) (r : ℝ) (hq : 1 ≤ q) (hr : 670 ≤ r)
    (hqr : (q : ℝ) ≤ r) :
    (q : ℝ) / Nat.totient q ≤ Frbook r := by sorry

end Helfgott
