-- Prove2me | Theorems.hex_42.hex_9c.Thm_LoeffenRenaud2010_Bridges_lower_exit_esscher_payoff_measurable
-- name    : LoeffenRenaud2010.Bridges.lower_exit_esscher_payoff_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:51:36.141508+00:00
-- url     : https://prove2.me/theorems/429ccffe-322e-5389-8188-623f675fe0df
-- title:
--   The exponential lower-exit payoff is measurable
-- statement:
--   Compose the measurable clock with joint path evaluation and set the payoff to zero at the infinite clock.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.lower_exit_esscher_payoff_measurable {Ω : Type*} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (q θ x : ℝ)
    (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hτ : Measurable (fun w => (Kyprianou.Ch08.tauMinus X (-x) w : ℝ≥0∞))) :
    Measurable (Kyprianou.Ch08.StageB.downEsscherPayoff X q θ x) := by
  sorry
