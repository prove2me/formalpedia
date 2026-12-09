-- Prove2me | Theorems.hex_28.hex_45.Thm_Noba2021_lemma5_6
-- name    : Noba2021.lemma5_6
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:35:43.294645+00:00
-- url     : https://prove2.me/theorems/2845a8fb-191a-538b-a824-76a7a2115201
-- title:
--   Lemma 5.6: selected value regularity
-- statement:
--   The selected value has a locally bounded first density and linear growth, and in unbounded variation a continuous first derivative with locally bounded second density. The first density lies between one and the injection cost at positive reserves, and above and at the upper barrier the chosen first and second densities are one and zero.
-- source:
--   Noba (2021), arXiv:1908.05906, Lemma 5.6, pp. 17–18.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem lemma5_6 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
  ∃ d e : ℝ → ℝ, Cline1 (v M q β (candidate M q β)) d ∧
    (¬ BV M → Cline2 (v M q β (candidate M q β)) d e) ∧
    (∀ x > 0, 1 ≤ d x ∧ d x ≤ β) ∧
    (∀ x ≥ candidate M q β, d x = 1 ∧ e x = 0) := by
  sorry

end Noba2021
