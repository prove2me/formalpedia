-- Prove2me | Theorems.hex_43.hex_6a.Thm_Kyprianou_Ch04_exercise45KLSCanonicalPhysicalWindowEqV1
-- name    : Kyprianou.Ch04.exercise45KLSCanonicalPhysicalWindowEqV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:30:55.284244+00:00
-- url     : https://prove2.me/theorems/436a1fd0-0776-57e3-9921-74e47a78e88f
-- title:
--   Canonical KLS physical jump windows identify the source measure
-- statement:
--   For the canonical model with a uniform closed-cutoff approximation, each separated mark window of the physical jump measure equals the driving Poisson window and is pathwise integrable. Use finite atomic windows, at-most-one time fibres and convergence of actual jumps.
-- source:
--   Kyprianou Chapter 2 and Exercise 4.5

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

open Function

namespace Kyprianou.Ch04
theorem exercise45KLSCanonicalPhysicalWindowEqV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν) (b : ℝ) (T : NNReal)
    (Z : NNReal → Ω → ℝ) (hZ : IsLevyProcess Z P)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n ∧ e n < 1)
    (he0 : Tendsto e atTop (nhds 0))
    (hU : ∀ᵐ w ∂P, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ s : NNReal, s ≤ T + 1 →
        |b * (s : ℝ) + Kyprianou.largeJumpProcess P ν N s w +
          Kyprianou.compensatedSmallJumpBand P ν N (e n) s w - Z s w| < δ) :
    let L : NNReal → Ω → ℝ := fun t w => leftLim (fun u => Z u w) t
    ∀ᵐ w ∂P, ∀ (B : Set ℝ), MeasurableSet B →
      (∃ a : ℝ, 0 < a ∧ B ⊆ {x : ℝ | a < |x|}) →
      let μ := Kyprianou.Ch04.pathJumpMeasure Z L w
      μ.restrict (Icc (0 : ℝ) (T : ℝ) ×ˢ B) =
        (N.N w).restrict (Ioc (0 : ℝ) (T : ℝ) ×ˢ B) ∧
      IntegrableOn Prod.snd (Icc (0 : ℝ) (T : ℝ) ×ˢ B) μ := by
  sorry
end Kyprianou.Ch04
