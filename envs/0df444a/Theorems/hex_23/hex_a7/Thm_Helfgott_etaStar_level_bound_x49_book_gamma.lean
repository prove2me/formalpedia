-- Prove2me | Theorems.hex_23.hex_a7.Thm_Helfgott_etaStar_level_bound_x49_book_gamma
-- name    : Helfgott.etaStar_level_bound_x49_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T02:24:20.807621+00:00
-- url     : https://prove2.me/theorems/23a76d83-d8f5-5e83-ad29-7c393901d4e1
-- title:
--   [gamma] Level-wise eta-star bound at modulus x/49 for n in [150000, r2]
-- statement:
--   True-gamma gamma-safe mirror of Helfgott.etaStar_level_bound_x49_book. Component of the layered pointwise envelope for the eta-star sum (book normalisation): level-wise eta-star bound at modulus x/49 for n in [150000, r2]. Split out of Helfgott.etaStar_minor_arc_profile_book so each of the four level facts of the layered envelope is tracked separately.
-- source:
--   True-gamma mirror of Helfgott.etaStar_level_bound_x49_book; calr3/ternary-goldbach MinorArcs/LinftyLevels.lean, book normalisation

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaStar_level_bound_x49_book_gamma (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (r₂ : ℕ) (h150 : 150000 < r₂)
    (hrange : (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6)
    (hxy : 2.16e20 * (r₂ : ℝ) ≤ 670 * (x / 49)) :
    (∀ n : ℕ, 150000 ≤ n → n ≤ r₂ → ∀ α ∉ majorArcs 8 n (x / 49),
        ‖coordinatedExpSum etaStar x α‖ ≤ (x / 49) * ghatYbook (x / 49) (n : ℝ)) := by sorry

end Helfgott
