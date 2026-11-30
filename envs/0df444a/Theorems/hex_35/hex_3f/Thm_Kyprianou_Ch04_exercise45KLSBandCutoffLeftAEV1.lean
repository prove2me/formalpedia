-- Prove2me | Theorems.hex_35.hex_3f.Thm_Kyprianou_Ch04_exercise45KLSBandCutoffLeftAEV1
-- name    : Kyprianou.Ch04.exercise45KLSBandCutoffLeftAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T09:16:58.656122+00:00
-- url     : https://prove2.me/theorems/353f8e16-f316-4629-b2fa-6ab3815464d0
-- title:
--   Strict Poisson cutoffs converge from below to the closed source cutoff
-- statement:
--   On a common conull event, the strict compensated finite-band cutoff converges from the left to the Chapter 2 compensated closed-band cutoff at each positive threshold below one and every time in the fixed compact horizon.
-- source:
--   Kyprianour Chapter 2 and Exercise 4.5

import Mathlib
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Strict cutoffs tend from below to the source closed cutoffs. -/
theorem Kyprianou.Ch04.exercise45KLSBandCutoffLeftAEV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ T : NNReal, ∀ᵐ w ∂P, ∀ a : ℝ, 0 < a → a < 1 → ∀ t ≤ T,
      Tendsto (fun e => A e t w) (nhdsWithin a (Iio a))
        (nhds (Kyprianou.compensatedSmallJumpBand P ν N a t w)) := by
  sorry
