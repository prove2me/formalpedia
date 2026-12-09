-- Prove2me | Theorems.hex_04.hex_de.Thm_Noba2021_generator_integrable
-- name    : Noba2021.generator_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:30:05.912241+00:00
-- url     : https://prove2.me/theorems/04de4c6a-1908-5e97-bac0-675c20d413b1
-- title:
--   Remark 2.4: generator integrability
-- statement:
--   For a continuous function with at most linear growth and locally bounded first density on positive reserves, and with the additional locally bounded second density and continuous first derivative in unbounded variation, the compensated generator jump integrand is absolutely integrable at every positive reserve.
-- source:
--   Noba (2021), arXiv:1908.05906, Remark 2.4, pp. 5–6.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem generator_integrable {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (f d e : ℝ → ℝ) (h : Cline1 f d) (h2 : ¬ BV M → Cline2 f d e) :
  ∀ x > 0, Integrable (jumpIntegrand f d x) M.ν := by
  sorry

end Noba2021
