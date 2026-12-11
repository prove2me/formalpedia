-- Prove2me | Theorems.hex_2f.hex_bb.Thm_Helfgott_thm_7_1_4_odd_book
-- name    : Helfgott.thm_7_1_4_odd_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T08:30:31.738335+00:00
-- url     : https://prove2.me/theorems/2fbbd8ff-495f-546e-b81a-984d4943d3ec
-- title:
--   Helfgott Theorem 7.1.4 (odd q): smoothed character-sum error bound under Platt GRH
-- statement:
--   Open leaf. For a primitive character of odd conductor q <= 150000, Platt verification at height 1e8/q: at level x >= 4.9e26 and |delta| <= 6e5/q, the smoothed character sum equals the principal-character main term (when q = 1) up to error (7.5e-8 + 7.7e6/sqrt(x))/sqrt(q) times x.
-- source:
--   Helfgott, arXiv:1501.05438, Theorem 7.1.4; reference Thm714.lean (Platt verification chain)

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook
import Definitions.hex_e4.hex_43.Def_Helfgott_cP_book
import Definitions.hex_56.hex_72.Def_Helfgott_GRHPlatt
import Definitions.hex_1f.hex_34.Def_Helfgott_ScharReal
open MeasureTheory Set FourierTransform
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

/-- [H, Thm 7.1.4] oddq ≤ 150000 (Platt verification at 1e8/q), with
|E| ≤ (7.5e-8 + 7.7e6/√x)/√q for |δ| ≤ 6e5/q. -/
theorem thm_7_1_4_odd_book {x : ℝ} (hx : 4.9e26 ≤ x) {q : ℕ} [NeZero q] (hodd : Odd q)
    (hq : q ≤ 150000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {δ : ℝ}
    (hδ : |δ| ≤ 600000 / q) :
    ‖Helfgott.ScharR χ (fun n => ((ArithmeticFunction.vonMangoldt n *
        TernaryGoldbach.Helfgott.etaPlus (n / x) : ℝ) : ℂ)) (δ / x) -
      (if q = 1 then 𝓕 (fun u => (TernaryGoldbach.Helfgott.etaPlus u : ℂ)) (-δ) * x else 0)‖ ≤
      ((7.5e-8 + 7.7e6 / √x) / √q) * x := by sorry

end Helfgott
