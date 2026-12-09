-- Prove2me | Theorems.hex_12.hex_62.Thm_Helfgott_cor_7_1_3_char_T0_book
-- name    : Helfgott.cor_7_1_3_char_T0_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T07:07:57.364057+00:00
-- url     : https://prove2.me/theorems/12623946-cfe2-59f4-908f-8d3a2ae9e31b
-- title:
--   the Platt truncation `T₀ = 10⁸/q` dominates `max(10π|δ|, 50)`
-- statement:
--   ## The truncation height is admissible
--
--   For $y\ge10^{25}$, $2\le q\le3\cdot10^5$ and $|\delta|\le4\cdot3\cdot10^5/q$ one has
--   $\max(10\pi|\delta|,50)\le10^8/q$: indeed $10\pi|\delta|\le10\pi\cdot1.2\cdot10^6/q<3.77\cdot10^7/q\le10^8/q$
--   (using $\pi<3.1416$), and $50\le10^8/q$ since $q\le3\cdot10^5$.
--
--   Elementary arithmetic; this is the hypothesis check $h_{T_0}$ of the port of `cor_7_1_3'`.
-- source:
--   calr3/ternary-goldbach MajorArcs/Cor713.lean (hT0 inside cor_7_1_3')

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError
open MeasureTheory FourierTransform
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem cor_7_1_3_char_T0_book {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hq : (q : ℝ) ≤ 300000) {δ : ℝ} (hδ : |δ| ≤ 4 * 300000 / q) :
    max (10 * π * |δ|) 50 ≤ 1e8 / q := by sorry

end Helfgott
