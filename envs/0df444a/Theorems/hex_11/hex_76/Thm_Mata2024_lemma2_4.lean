-- Prove2me | Theorems.hex_11.hex_76.Thm_Mata2024_lemma2_4
-- name    : Mata2024.lemma2_4
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:18:54.442185+00:00
-- url     : https://prove2.me/theorems/1176d0f8-03af-5a13-870a-b7f954bdc01d
-- title:
--   Lemma 2.4: optimality within the barrier class
-- statement:
--   The selected candidate maximises the expected net value over all eligible double-barrier policies for every real initial reserve.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 2.4.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem lemma2_4 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) :
  ∀ x b : ℝ, Eligible M b → barrierValue M q r β b x w ≤ barrierValue M q r β (candidate M (q+r) r β w) x w := by
  sorry

end Mata2024
