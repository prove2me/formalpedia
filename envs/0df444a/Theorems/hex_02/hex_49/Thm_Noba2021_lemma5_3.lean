-- Prove2me | Theorems.hex_02.hex_49.Thm_Noba2021_lemma5_3
-- name    : Noba2021.lemma5_3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:34:11.258279+00:00
-- url     : https://prove2.me/theorems/024947a0-8361-5e4e-8b87-0a44dbf9cd39
-- title:
--   Lemma 5.3: density in initial reserve
-- statement:
--   For every positive barrier the net value is locally absolutely continuous in initial reserve, and its density on the open reserve interval is the discounted upper exit transform plus the injection cost multiplied by the discounted lower exit transform.
-- source:
--   Noba (2021), arXiv:1908.05906, Lemma 5.3, equation (5.3).

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem lemma5_3 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (β a : ℝ) (ha : 0 < a) :
  ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 a, x ≤ y →
      v M q β a y - v M q β a x =
        ∫ u in x..y, phiUp M q a u + β * phiDown M q a u := by
  sorry

end Noba2021
