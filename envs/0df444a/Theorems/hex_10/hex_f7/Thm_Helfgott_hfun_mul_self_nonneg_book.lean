-- Prove2me | Theorems.hex_10.hex_f7.Thm_Helfgott_hfun_mul_self_nonneg_book
-- name    : Helfgott.hfun_mul_self_nonneg_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T14:23:44.62863+00:00
-- url     : https://prove2.me/theorems/10f7a65d-0a0e-52e0-92d2-d48adcc62a5a
-- title:
--   Identities and nonnegativity for level function h
-- statement:
--   Two elementary identities for the level function h(z) = 0.276 z^{-1/6} (log z)^{3/2} + 1234 z^{-1/3} log z.
--
--   First, for z > 0 the product h(z) z equals 0.276 z^{5/6} (log z)^{3/2} + 1234 z^{2/3} log z. Second, h(u) is nonnegative for u >= 1. These identities are used when the Mellin scale of the eta_* smoothing is multiplied back into the level majorant in the level-wise minor-arc estimate.
-- source:
--   calr3/ternary-goldbach LinftyLevels.lean hfun_mul_self/hfun_nonneg

import Mathlib
import Definitions.hex_f0.hex_95.Def_Helfgott_GhatY
open Real Set MeasureTheory Filter Topology

namespace Helfgott

theorem hfun_mul_self_nonneg_book {z : ℝ} (hz : 0 < z) :
    (0.276 * z ^ (5 / 6 : ℝ) * Real.log z ^ (3 / 2 : ℝ) +
        1234 * z ^ (2 / 3 : ℝ) * Real.log z = hfun z * z) ∧
    (∀ {u : ℝ}, 1 ≤ u → 0 ≤ hfun u) := by sorry

end Helfgott
