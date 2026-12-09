-- Prove2me | solution 1 for Noba2021.lemma4_2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:21:07.362839+00:00
-- url     : https://prove2.me/submissions/177a3aaf-0e7c-44e8-8631-1bd3cc35f7e3

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f4.hex_a6.Thm_Noba2021_Bridges_barrierWidthRawSqueeze
import Theorems.hex_84.hex_c9.Thm_Noba2021_Bridges_widthDerivativeFromSqueeze
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M)
    (q : ℝ) (hq : 0 < q) (x a : ℝ) (ha : 0 < a) :
    let den := 1 - nu M q a * nuX M q 0 a;
    0 < den ∧
    Tendsto (fun ε : ℝ => (VL M q x (a+ε)-VL M q x a)/ε) (𝓝[>] 0) (𝓝 (-nuX M q x a / den)) ∧
    Tendsto (fun ε : ℝ => (VR M q x (a+ε)-VR M q x a)/ε) (𝓝[>] 0) (𝓝 (-nuX M q x a * nu M q a / den)) := by
  have H := Noba2021.Bridges.widthDerivativeFromSqueeze M q x a hq ha
    (fun ε he => by
      have H := Noba2021.Bridges.barrierWidthRawSqueeze M hM q x a (a+ε) hq ha
        (lt_add_of_pos_right _ he)
      simpa only [add_sub_cancel_left] using H)
  simpa only [neg_div,neg_mul] using H
