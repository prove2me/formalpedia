-- Prove2me | Theorems.hex_2e.hex_1c.Thm_Noba2021_Bridges_candidateFullDensityProfile
-- name    : Noba2021.Bridges.candidateFullDensityProfile
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:13:47.176129+00:00
-- url     : https://prove2.me/theorems/2e1cc48d-7324-55d8-965d-4c8d1f9f2061
-- title:
--   Candidate value has a global antitone primitive density
-- statement:
--   Glue the interior discount mixture to the affine exterior and identify the unbounded-variation density with reflected exit.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5d.hex_23.Thm_Noba2021_candidate_properties
import Theorems.hex_dd.hex_72.Thm_Noba2021_exit_continuity
import Theorems.hex_62.hex_c4.Thm_Noba2021_lemma5_4
import Theorems.hex_5a.hex_0c.Thm_Noba2021_Bridges_barrierReserveIntegral
import Theorems.hex_09.hex_42.Thm_Noba2021_Bridges_candidateAntitoneInteriorDensity
import Theorems.hex_65.hex_50.Thm_Noba2021_Bridges_barrierDensityGlobalProfile
import Theorems.hex_e2.hex_c0.Thm_Noba2021_Bridges_upperReflectedExitTransform

import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.candidateFullDensityProfile {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
    let a := candidate M q β
    let f := v M q β a
    ∃ d : ℝ → ℝ, Continuous f ∧ Antitone d ∧ (∀ x, d x ∈ Icc 1 β) ∧
      (∀ x ≥ a, d x = 1) ∧ (∀ x y, x ≤ y → f y-f x = ∫ u in x..y, d u) ∧
      (¬ BV M → ∀ x > 0, d x =
        β * ∫ ω, disc q (firstBelow (upper M a (min x a)) 0 ω) ∂P) := by sorry
