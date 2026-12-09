-- Prove2me | solution 1 for fline_vi_pair_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T18:27:43.959815+00:00
-- url     : https://prove2.me/submissions/9f4920b1-55f3-46f7-8bba-63727f948e90

import Mathlib
import Theorems.hex_47.hex_15.Thm_fline_plancherel_book
import Theorems.hex_3c.hex_90.Thm_norm_integral_hZeta_book

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real Topology
open Helfgott

theorem solution :
(∀ (δ t : ℝ), HasDerivAt (fline δ) (flineD δ t) t) ∧
    (∀ δ : ℝ, Continuous (flineD δ)) ∧
    (∀ δ : ℝ, Integrable fun t => ‖fline δ t‖ ^ 2) ∧
    (∀ δ : ℝ, Integrable fun t => ‖flineD δ t‖ ^ 2) ∧
    (∀ δ : ℝ, ∫ t, ‖fline δ t‖ ^ 2 ≤ 2 * π * 0.6647) ∧
    (∀ δ : ℝ, ∫ t, ‖flineD δ t‖ ^ 2 ≤ 2 * π * 0.1707) ∧
    (∀ (δ : ℝ) (t : ℝ), mellin (fδ δ) (((1 / 2 : ℝ) : ℂ) + t * I) = fline δ t) ∧
    (∀ (delta : ℝ) {x : ℝ}, 0 < x →
      ‖∫ y : ℝ, hZeta (fδ delta) x (((- 1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
        x ^ (-(1 / 2) : ℝ) * Vzc delta) := by
  exact ⟨fline_plancherel_book.1, fline_plancherel_book.2.1, fline_plancherel_book.2.2.1,
    fline_plancherel_book.2.2.2.1, fline_plancherel_book.2.2.2.2.1,
    fline_plancherel_book.2.2.2.2.2.1, fline_plancherel_book.2.2.2.2.2.2,
    norm_integral_hZeta_book⟩
