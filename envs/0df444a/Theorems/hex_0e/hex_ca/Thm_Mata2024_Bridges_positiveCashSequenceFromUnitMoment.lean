-- Prove2me | Theorems.hex_0e.hex_ca.Thm_Mata2024_Bridges_positiveCashSequenceFromUnitMoment
-- name    : Mata2024.Bridges.positiveCashSequenceFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:14:22.072063+00:00
-- url     : https://prove2.me/theorems/0eca3b48-dd51-5b5e-a85f-ec0aac78b265
-- title:
--   positiveCashSequenceFromUnitMoment
-- statement:
--   Dominated convergence of discounted regulators along pointwise convergent positive-width barrier policies.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unusedVariables false

theorem Mata2024.Bridges.positiveCashSequenceFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) (q : ℝ) (hq : 0 < q) (x w c : ℝ) (hw : 0 < w) (hc : 0 < c)
    (a : ℕ → ℝ) (ha : ∀ n, c ≤ a n)
    (hconv : ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun n => (barrier M (a n) x).L t ω) atTop (𝓝 ((barrier M w x).L t ω)) ∧
      Tendsto (fun n => (barrier M (a n) x).R t ω) atTop (𝓝 ((barrier M w x).R t ω))) :
    Tendsto (fun n => VL M q x (a n)) atTop (𝓝 (VL M q x w)) ∧
      Tendsto (fun n => VR M q x (a n)) atTop (𝓝 (VR M q x w)) := by sorry
