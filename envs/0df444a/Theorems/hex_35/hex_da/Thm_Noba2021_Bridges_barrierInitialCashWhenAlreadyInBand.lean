-- Prove2me | Theorems.hex_35.hex_da.Thm_Noba2021_Bridges_barrierInitialCashWhenAlreadyInBand
-- name    : Noba2021.Bridges.barrierInitialCashWhenAlreadyInBand
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:56.447543+00:00
-- url     : https://prove2.me/theorems/35dae207-bb56-57a9-842c-dc10f805053a
-- title:
--   No time-zero dividend or injection is made when the reserve starts inside the barrier band
-- statement:
--   Time-zero charges are atoms; contact, mutual singularity and the reserve equation exclude both initial payments.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_3a.hex_40.Thm_Noba2021_Bridges_initialRegulatorAtom
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.barrierInitialCashWhenAlreadyInBand {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a x : ℝ) (ha : Eligible M a) (hx : x∈Icc 0 a) :
    let π := barrier M a x
    ∀ᵐ ω ∂P, π.L 0 ω=0 ∧ π.R 0 ω=0 ∧ reserve M x π 0 ω=x := by sorry
