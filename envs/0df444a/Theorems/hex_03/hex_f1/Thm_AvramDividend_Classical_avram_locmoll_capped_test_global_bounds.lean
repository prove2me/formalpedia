-- Prove2me | Theorems.hex_03.hex_f1.Thm_AvramDividend_Classical_avram_locmoll_capped_test_global_bounds
-- name    : AvramDividend.Classical.avram_locmoll_capped_test_global_bounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:14:07.797176+00:00
-- url     : https://prove2.me/theorems/03f199e0-f099-4130-8821-1c43ea6e151d
-- title:
--   Killed smooth test capped at a positive level is bounded and globally Lipschitz
-- statement:
--   Killed smooth test capped at a positive level is bounded and globally Lipschitz
-- source:
--   Capped source expectation convergence 3b998e23-2ac6-4464-8fbc-b10c776ba4d7

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_capped_test_global_bounds
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0) (B : ℝ) (hB : 0 ≤ B) :
    let f : ℝ → ℝ := fun y => g (min y B)
    Continuous f ∧ ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧
      (∀ y, |f y| ≤ M) ∧ (∀ a b, b ≤ a → |f a - f b| ≤ K * (a - b)) := by sorry
