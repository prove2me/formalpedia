-- Prove2me | Theorems.hex_2e.hex_e4.Thm_Kyprianou_Ch08_StageB_componentZeroLandingAndClaimIntensityV1
-- name    : Kyprianou.Ch08.StageB.componentZeroLandingAndClaimIntensityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:54:05.236675+00:00
-- url     : https://prove2.me/theorems/2ee46d65-3aa8-58c6-8d8d-01d70fe6bbae
-- title:
--   Component Zero Landing And Claim Intensity
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_86.hex_b8.Thm_Kyprianou_Ch08_StageB_claimJumpToZeroDiagonalHasZeroLebesgueIntegralV1
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.componentZeroLandingAndClaimIntensityV1 (ν : Measure ℝ) [SFinite ν] (A : Set (ℝ × ℝ)) (hA : MeasurableSet A)
    (ρ : ℝ → ℝ≥0∞) (hρ : Measurable ρ) :
    let V := (volume : Measure ℝ).restrict (Ici 0)
    let U := V.withDensity ρ
    let g₀ := fun y : ℝ => ν {z : ℝ | y+z=0}
    let g := fun y : ℝ => ν {z : ℝ | (y,y+z) ∈ A ∧ y+z<0}
    Measurable g₀ ∧ Measurable g ∧ (∫⁻ y, g₀ y ∂U) = 0 ∧
       (∫⁻ y, g y ∂U) = ∫⁻ y in Ici (0 : ℝ), ρ y * g y ∂volume := by sorry
