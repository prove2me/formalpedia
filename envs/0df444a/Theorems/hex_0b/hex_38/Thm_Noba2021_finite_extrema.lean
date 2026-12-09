-- Prove2me | Theorems.hex_0b.hex_38.Thm_Noba2021_finite_extrema
-- name    : Noba2021.finite_extrema
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:31:42.293587+00:00
-- url     : https://prove2.me/theorems/0b381aeb-aaf3-5670-a05d-1051be8325a6
-- title:
--   Support: finite expected compact-horizon extrema
-- statement:
--   For a nonmonotone Lévy process with finite unit-time absolute first moment, the supremum of absolute reserve increments over each compact time interval is integrable.
-- source:
--   Noba (2021), arXiv:1908.05906, Lemma 3.2, equations (3.4)–(3.7).

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem finite_extrema {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) :
  ∀ T : ℝ≥0, Integrable (fun ω => LevyExtrema.SBA.runSup (fun t => |M.X t ω|) T) P := by
  sorry

end Noba2021
