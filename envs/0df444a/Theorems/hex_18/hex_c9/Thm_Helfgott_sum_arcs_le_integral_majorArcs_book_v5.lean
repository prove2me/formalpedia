-- Prove2me | Theorems.hex_18.hex_c9.Thm_Helfgott_sum_arcs_le_integral_majorArcs_book_v5
-- name    : Helfgott.sum_arcs_le_integral_majorArcs_book_v5
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T02:29:08.660852+00:00
-- url     : https://prove2.me/theorems/18c9fc34-fd81-5f8e-bc7e-98464d3c14b0
-- title:
--   Disjointness direction: per-modulus arc sum bounded by the major-arc integral (Helfgott 14.7, corrected premise)
-- statement:
--   For x >= 4.9e26, the double sum over q in Qset(150000) and reduced residues b in Bset(q) of the integral over arc 8 150000 x q b of |S_eta+(alpha,x)|^2 is at most the integral over (0,1] intersect the major arcs. This is the disjointness (lower) bound; the premise delta_0 Q^2 <= x/2 holds automatically for x >= 4.9e26.
-- source:
--   Helfgott, https://arxiv.org/abs/1501.05438, (14.7); reference TernaryGoldbach/MajorArcs/ArcsEq.lean

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook
open MeasureTheory Set
open scoped BigOperators Classical

namespace Helfgott

theorem sum_arcs_le_integral_majorArcs_book_v5 {x : ℝ} (hx : (49 : ℝ) * 10 ^ 25 ≤ x) :
    (∑ q ∈ Qset 150000, ∑ b ∈ Bset q,
        ∫ y in arc 8 150000 x q b, ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x y‖ ^ 2) ≤
      ∫ alpha in Set.Ioc (0 : ℝ) 1 ∩ TernaryGoldbach.Helfgott.majorArcs 8 150000 x, ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x alpha‖ ^ 2 := by sorry

end Helfgott
