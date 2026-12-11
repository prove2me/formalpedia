-- Prove2me | Theorems.hex_1d.hex_e1.Thm_Helfgott_arc_chars_book_v2
-- name    : Helfgott.arc_chars_book_v2
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T07:57:24.522464+00:00
-- url     : https://prove2.me/theorems/1de11207-35e5-54ed-8109-429a57611420
-- title:
--   Major-arc character-sum three-way bound (Helfgott Lemma 10.3.1, Step B), corrected Fourier transform
-- statement:
--   Open leaf: the three pointwise major-arc estimates at the heart of Lemma 10.3.1: lower and upper comparison of the reduced-residue exponential-sum mass with the principal term, plus the principal-character Fourier approximation, for x at least 4.9e26 and beta inside the arc.
-- source:
--   Helfgott, arXiv:1501.05438, Lemma 10.3.1; reference ArcChars.lean arc_chars

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_8d.hex_40.Def_Helfgott_EtaPlusL2_v4
import Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook
import Definitions.hex_71.hex_3f.Def_Helfgott_coprimePart
import Definitions.hex_e4.hex_43.Def_Helfgott_cP_book
open MeasureTheory Set FourierTransform
open scoped BigOperators Classical

namespace Helfgott

theorem arc_chars_book_v2 {x : ℝ} (hx : 4.9e26 ≤ x) {q : ℕ}
    (hq1 : 1 ≤ q) (hqt : (qt q : ℝ) ≤ 300000) {β : ℝ}
    (hβ : |β * x| ≤ 1200000 / qt q) :
    ((if Squarefree q then (1:ℝ) else 0) / q.totient *
        ‖TernaryGoldbach.expTsum (coprimePart q (cP x)) β‖ ^ 2 ≤
      ∑ b ∈ Bset q, ‖TernaryGoldbach.expTsum (coprimePart q (cP x)) ((b : ℝ) / q + β)‖ ^ 2 ∧
    ∑ b ∈ Bset q, ‖TernaryGoldbach.expTsum (coprimePart q (cP x)) ((b : ℝ) / q + β)‖ ^ 2 ≤
      (if Squarefree q then (1:ℝ) else 0) / q.totient *
        ‖TernaryGoldbach.expTsum (coprimePart q (cP x)) β‖ ^ 2 + (4.25e-7 * x) ^ 2) ∧
    ‖TernaryGoldbach.expTsum (coprimePart q (cP x)) β -
        𝓕 TernaryGoldbach.MajorArcs.etaPC (-(β * x)) * x‖ ≤ 2.83e-7 * x := by sorry

end Helfgott
