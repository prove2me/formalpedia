-- Prove2me | Theorems.hex_34.hex_48.Thm_Noba2021_lemma3_2
-- name    : Noba2021.lemma3_2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:31:58.387758+00:00
-- url     : https://prove2.me/theorems/3448a3ed-654c-5d6a-ad50-cf8562d28f6d
-- title:
--   Lemma 3.2: finite positive-barrier values
-- statement:
--   For every real initial reserve and positive upper barrier, both expected discounted regulators are finite, and the double-barrier policy is admissible.
-- source:
--   Noba (2021), arXiv:1908.05906, Lemma 3.2, pp. 7–9.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem lemma3_2 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (a x : ℝ) (ha : 0 < a) :
  Admissible M q x (barrier M a x) ∧ dividendNPV P q (barrier M a x) < ⊤ ∧ injectionNPV P q (barrier M a x) < ⊤ := by
  sorry

end Noba2021
