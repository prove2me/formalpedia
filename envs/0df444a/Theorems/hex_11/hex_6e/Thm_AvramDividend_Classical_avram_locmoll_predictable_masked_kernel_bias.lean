-- Prove2me | Theorems.hex_11.hex_6e.Thm_AvramDividend_Classical_avram_locmoll_predictable_masked_kernel_bias
-- name    : AvramDividend.Classical.avram_locmoll_predictable_masked_kernel_bias
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:49:49.218341+00:00
-- url     : https://prove2.me/theorems/116ecf32-3cdb-5a10-a853-7987cfa5e3c6
-- title:
--   Predictable masked expectation bound from a uniform deterministic Lévy transition kernel bound
-- statement:
--   A bounded measurable kernel evaluated at a right-continuous-filtration measurable state and a future increment has its masked expectation bounded by the uniform bound on the stationary transition integral at each active state. This follows from independence and Fubini.
-- source:
--   Avram Proposition 4(i), parent 5edfd1d5-71d9-4937-a68d-dfb3a1c99599; right-continuous increment independence baf51c16-b8db-418a-ac69-e05fccfaa155.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_predictable_masked_kernel_bias
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t)
    (Y : Ω → ℝ) (hY : Measurable[𝓕.rightCont s] Y)
    (W : Set Ω) (hW : MeasurableSet[𝓕.rightCont s] W)
    (F : ℝ → ℝ → ℝ) (hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2))
    (M K : ℝ) (hM : ∀ y z, |F y z| ≤ M) (hK : 0 ≤ K)
    (hb : ∀ ω ∈ W, |∫ ω', F (Y ω) (X.X (t-s) ω') ∂P| ≤ K) :
    |∫ ω, W.indicator (fun ω' => F (Y ω') (X.X t ω' - X.X s ω')) ω ∂P| ≤ K := by sorry
