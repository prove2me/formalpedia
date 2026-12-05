-- Prove2me | Theorems.hex_42.hex_4e.Thm_Kyprianou_Ch08_StageB_source_nonnegative_tilt_density_martingale
-- name    : Kyprianou.Ch08.StageB.source_nonnegative_tilt_density_martingale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:46:06.155764+00:00
-- url     : https://prove2.me/theorems/424eb0f4-a02b-533d-9ede-3bec20f0e9df
-- title:
--   Source Esscher density martingale at a nonnegative tilt
-- statement:
--   The ordinary spectrally negative source Laplace exponent at a nonnegative tilt normalizes the pathwise density to a right-continuous martingale of mean one, with no additional negative-moment assumption.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_f5.hex_17.Def_Kyprianou_Ch03_EsscherDensity
import Theorems.hex_cc.hex_d8.Thm_Kyprianou_Ch03_expMoment_forward
import Theorems.hex_7b.hex_a9.Thm_Kyprianou_Ch03_esscherDensityMartingaleRightContinuousV1
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set MeasureTheory Filter Topology ProbabilityTheory Kyprianou.Ch08
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.source_nonnegative_tilt_density_martingale (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 m) (hF : HasCompletedNaturalFiltration P D F)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    let Z := fun (t : ℝ≥0) w => Real.exp (θ * D.X t w - ψ θ * (t : ℝ))
    Martingale Z F P ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => Z s w) (Ici t) t) ∧
      (∀ t : ℝ≥0, (∫ w, Z t w ∂P) = 1) := by sorry
