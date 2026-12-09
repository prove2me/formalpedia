-- Prove2me | Theorems.hex_28.hex_7a.Thm_Noba2021_Bridges_exteriorAbsoluteMomentIntegrable
-- name    : Noba2021.Bridges.exteriorAbsoluteMomentIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:58:01.069612+00:00
-- url     : https://prove2.me/theorems/287a8592-2719-5072-ab6d-abc08d3a05da
-- title:
--   First absolute moment outside a small cutoff
-- statement:
--   On any fixed region bounded away from zero the affine envelope is integrable.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.exteriorAbsoluteMomentIntegrable (μ : Measure ℝ) (hν : IsLevyMeasure μ) (r : ℝ) (hr : 0 < r)
    (hbig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} μ) :
    IntegrableOn (fun z : ℝ => 1+|z|) {z : ℝ | r ≤ |z|} μ := by sorry
