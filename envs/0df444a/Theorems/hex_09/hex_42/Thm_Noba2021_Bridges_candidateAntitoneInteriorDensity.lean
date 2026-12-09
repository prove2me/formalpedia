-- Prove2me | Theorems.hex_09.hex_42.Thm_Noba2021_Bridges_candidateAntitoneInteriorDensity
-- name    : Noba2021.Bridges.candidateAntitoneInteriorDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:08:14.043156+00:00
-- url     : https://prove2.me/theorems/09421d31-bc36-50b9-ad13-dfe02ee0468e
-- title:
--   The optimal-width interior slope has an antitone version
-- statement:
--   Interpolate strict and limiting weak reflected exit discounts to the inverse injection price; the resulting density is the same at continuity points.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5d.hex_23.Thm_Noba2021_candidate_properties
import Theorems.hex_ee.hex_40.Thm_Noba2021_Bridges_weakReflectedExitIdentity
import Theorems.hex_60.hex_b5.Thm_Noba2021_Bridges_drawdownDiscountRightLevelContinuous
import Theorems.hex_ea.hex_47.Thm_Noba2021_Bridges_thresholdDiscountMixture
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.candidateAntitoneInteriorDensity {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q)
    (β : ℝ) (hβ : 1 < β) (ha : 0 < candidate M q β) :
    let a := candidate M q β
    ∃ d : ℝ → ℝ, Antitone d ∧ d a = 1 ∧
      (∀ x ≤ a, d x ∈ Icc 1 β) ∧
      (∀ x ∈ Ioo 0 a, ContinuousWithinAt (phiUp M q a) (Icc 0 a) x →
        ContinuousWithinAt (phiDown M q a) (Icc 0 a) x →
        d x = phiUp M q a x + β*phiDown M q a x) := by sorry
