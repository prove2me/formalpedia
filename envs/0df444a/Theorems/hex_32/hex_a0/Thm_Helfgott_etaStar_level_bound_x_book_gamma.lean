-- Prove2me | Theorems.hex_32.hex_a0.Thm_Helfgott_etaStar_level_bound_x_book_gamma
-- name    : Helfgott.etaStar_level_bound_x_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T02:24:36.57189+00:00
-- url     : https://prove2.me/theorems/32a094df-9fc3-5648-8339-9ba62d6cee50
-- title:
--   [gamma] Level-wise eta-star bound at modulus x, level 150000
-- statement:
--   True-gamma gamma-safe mirror of Helfgott.etaStar_level_bound_x_book. Component of the layered pointwise envelope for the eta-star sum (book normalisation): level-wise eta-star bound at modulus x, level 150000. Split out of Helfgott.etaStar_minor_arc_profile_book so each of the four level facts of the layered envelope is tracked separately.
-- source:
--   True-gamma mirror of Helfgott.etaStar_level_bound_x_book; calr3/ternary-goldbach MinorArcs/LinftyLevels.lean, book normalisation

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaStar_level_bound_x_book_gamma (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (r₂ : ℕ) (h150 : 150000 < r₂)
    (hrange : (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6)
    (hxy : 2.16e20 * (r₂ : ℝ) ≤ 670 * (x / 49)) :
    (∀ α ∉ majorArcs 8 150000 x,
        ‖coordinatedExpSum etaStar x α‖ ≤ (x / 49) * ghatYbook (x / 49) ((150000 : ℕ) : ℝ)) := by sorry

end Helfgott
