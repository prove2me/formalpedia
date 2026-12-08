-- Prove2me | Theorems.hex_0e.hex_61.Thm_LoeffenRenaud2010_Bridges_actual_infinite_mean_run_optimal
-- name    : LoeffenRenaud2010.Bridges.actual_infinite_mean_run_optimal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:00:10.748305+00:00
-- url     : https://prove2.me/theorems/0e61e915-ce94-55c9-b430-05e6b1ed32d0
-- title:
--   Immediate liquidation is optimal with infinite mean jump loss
-- statement:
--   Positive survival time exposes a strategy to an infinite expected discounted deficit; zero survival time pays at most the initial reserve and penalty constant.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_infinite_mean_run_optimal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q) (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1) :
    (¬ LoeffenRenaud2010.finiteMean X.ν) → LoeffenRenaud2010.runOptimal X q S K := by
  sorry
