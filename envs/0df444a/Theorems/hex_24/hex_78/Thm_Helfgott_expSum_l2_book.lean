-- Prove2me | Theorems.hex_24.hex_78.Thm_Helfgott_expSum_l2_book
-- name    : Helfgott.expSum_l2_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T15:42:26.180257+00:00
-- url     : https://prove2.me/theorems/24787b52-0605-5e4a-af9f-596740f606e5
-- title:
--   Plancherel identity for the exponential sum
-- statement:
--   Plancherel for an absolutely convergent exponential sum on the circle: $\int_{\mathbb R/\mathbb Z} |\sum_n a_n e(\alpha n)|^2\,d\alpha = \sum_n |a_n|^2$, the Fourier coefficients being orthogonal with unit norm.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/Plancherel.lean: setIntegral_norm_sq_expTsum

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem expSum_l2_book {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    (∫ α, ‖expSum a α‖ ^ 2 ∂AddCircle.haarAddCircle) = ∑' n, ‖a n‖ ^ 2 := by sorry

end Helfgott
