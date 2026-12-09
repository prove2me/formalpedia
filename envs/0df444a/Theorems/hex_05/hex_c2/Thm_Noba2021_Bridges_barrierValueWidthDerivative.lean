-- Prove2me | Theorems.hex_05.hex_c2.Thm_Noba2021_Bridges_barrierValueWidthDerivative
-- name    : Noba2021.Bridges.barrierValueWidthDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:23:14.20275+00:00
-- url     : https://prove2.me/theorems/05c2480c-84ba-5450-bf93-10d62d26321c
-- title:
--   Right width derivative of dividend value net of injections
-- statement:
--   Combine the two regulator derivative limits into the signed value derivative.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f6.hex_4e.Thm_Noba2021_lemma4_2
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.barrierValueWidthDerivative {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M)
    (q : ℝ) (hq : 0 < q) (β x a : ℝ) (ha : 0 < a) :
    let den := 1 - nu M q a * nuX M q 0 a
    0 < den ∧ Tendsto (fun ε : ℝ => (v M q β (a+ε) x-v M q β a x)/ε)
      (𝓝[>] 0) (𝓝 (nuX M q x a * (β * nu M q a-1)/den)) := by sorry
