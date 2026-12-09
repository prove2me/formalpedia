-- Prove2me | Theorems.hex_00.hex_cd.Thm_Noba2021_Bridges_indepAfterAddingNullSets
-- name    : Noba2021.Bridges.indepAfterAddingNullSets
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:35:36.567057+00:00
-- url     : https://prove2.me/theorems/00cd537a-46ee-52ee-8a9d-620a1d84fe26
-- title:
--   Independence is preserved when a complete filtration admits all null sets
-- statement:
--   Any event in the augmented sigma-algebra is almost surely equal to an original event.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Noba2021.Bridges.indepAfterAddingNullSets {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (mA mB : MeasurableSpace Ω)
    (hA : mA ≤ mΩ) (hB : mB ≤ mΩ) (h : Indep mA mB P) :
    let N : Unit → MeasurableSpace Ω := fun _ => MeasurableSpace.generateFrom {s : Set Ω | P s=0}
    Indep mA (mB ⊔ N ()) P := by sorry
