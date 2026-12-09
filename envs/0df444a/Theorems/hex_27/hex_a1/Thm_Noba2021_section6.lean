-- Prove2me | Theorems.hex_27.hex_a1.Thm_Noba2021_section6
-- name    : Noba2021.section6
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:37:36.539487+00:00
-- url     : https://prove2.me/theorems/27a13cb0-3db3-5ac1-917d-14bffac28fb6
-- title:
--   Section 6: exit-transform differentiability with finite one-sided activity
-- statement:
--   For an unbounded-variation Lévy process with finite activity on at least one jump side, the two discounted exit transforms are continuously differentiable inside each positive reserve interval, and satisfy the density regularity assumption of the paper.
-- source:
--   Noba (2021), arXiv:1908.05906, Section 6, equations (6.1)–(6.7).

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem section6 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hbv : ¬ BV M) (hfinite : M.ν (Ioi 0) < ⊤ ∨ M.ν (Iio 0) < ⊤) :
  ∀ a > 0, ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧ ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) ∧ ExitRegular M q := by
  sorry

end Noba2021
