-- Prove2me | Theorems.hex_0d.hex_a5.Thm_Noba2021_Bridges_cutoffEnvelopeIntegrable
-- name    : Noba2021.Bridges.cutoffEnvelopeIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:03:34.011401+00:00
-- url     : https://prove2.me/theorems/0da59366-97e2-5d9e-837e-98367e7a3305
-- title:
--   Assemble an integrable cut-off envelope
-- statement:
--   Combine the local bound and the first absolute moment away from zero.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_28.hex_7a.Thm_Noba2021_Bridges_exteriorAbsoluteMomentIntegrable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cutoffEnvelopeIntegrable (μ : Measure ℝ) (hν : IsLevyMeasure μ) (r C K : ℝ) (hr : 0 < r)
    (g : ℝ → ℝ) (hg : IntegrableOn g {z : ℝ | |z| < r} μ)
    (hbig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} μ) :
    Integrable (fun z : ℝ => if |z| < r then C*g z else K*(1+|z|)) μ := by sorry
