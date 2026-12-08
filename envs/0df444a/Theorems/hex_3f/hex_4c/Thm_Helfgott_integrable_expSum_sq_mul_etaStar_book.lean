-- Prove2me | Theorems.hex_3f.hex_4c.Thm_Helfgott_integrable_expSum_sq_mul_etaStar_book
-- name    : Helfgott.integrable_expSum_sq_mul_etaStar_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T15:42:33.976283+00:00
-- url     : https://prove2.me/theorems/3f4c2e2c-2272-5c94-b0d3-1ed6c3a01709
-- title:
--   Integrability of the weighted integrand
-- statement:
--   The product $\alpha \mapsto |\sum_n a_n e(\alpha n)|^2 \cdot |\sum_n \Lambda(n)\eta_*(n/x) e(\alpha n)|$ is integrable against Haar measure on $\mathbb R/\mathbb Z$, both factors being continuous and bounded on the compact circle.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/Thm1321.lean: proof of thm_13_2_1 (integrability of u and uv)

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem integrable_expSum_sq_mul_etaStar_book {x : ℝ} (hx : 0 < x) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) :
    Integrable (fun α : AddCircle (1 : ℝ) =>
      ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 * ‖coordinatedExpSum etaStar x α‖)
      AddCircle.haarAddCircle := by sorry

end Helfgott
