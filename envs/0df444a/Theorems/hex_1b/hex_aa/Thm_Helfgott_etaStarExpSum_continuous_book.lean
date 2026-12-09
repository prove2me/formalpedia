-- Prove2me | Theorems.hex_1b.hex_aa.Thm_Helfgott_etaStarExpSum_continuous_book
-- name    : Helfgott.etaStarExpSum_continuous_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T02:35:06.286021+00:00
-- url     : https://prove2.me/theorems/1baa8473-2e1f-59cb-9032-53ed10a5fa59
-- title:
--   Continuity of the eta-star exponential sum
-- statement:
--   For every x > 0 the function of the circle variable sending alpha to the coordinated exponential sum of the smoothed weight etaStar at scale x, namely the sum over n of Lambda(n) etaStar(n/x) e(n alpha), is continuous on the compact circle group. Continuity on the compact circle then yields a uniform bound, which is the second factor's boundedness needed for the weighted-integrand integrability statement.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/LinftyLevels.lean (S_{eta_*} construction)

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem etaStarExpSum_continuous_book {x : ℝ} (hx : 0 < x) :
    Continuous (fun α : AddCircle (1 : ℝ) => coordinatedExpSum etaStar x α) := by sorry

end Helfgott
