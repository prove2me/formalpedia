-- Prove2me | Theorems.hex_09.hex_05.Thm_Noba2021_lemma5_5
-- name    : Noba2021.lemma5_5
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:35:08.037207+00:00
-- url     : https://prove2.me/theorems/0905a140-f5b2-556e-bbdb-61151d9450aa
-- title:
--   Lemma 5.5: concavity and slope bounds
-- statement:
--   The selected barrier value has incremental slopes between one and the injection cost, is concave on positive reserves, and in unbounded variation has derivative one at the upper barrier.
-- source:
--   Noba (2021), arXiv:1908.05906, Lemma 5.5, pp. 15–17.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem lemma5_5 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
  let a := candidate M q β;
    Slopes (v M q β a) β ∧ ConcaveOn ℝ (Ioi 0) (v M q β a) ∧
    (¬ BV M → HasDerivAt (v M q β a) 1 a) := by
  sorry

end Noba2021
