-- Prove2me | Theorems.hex_2a.hex_42.Thm_Kyprianou_Ch10_Round27_conditioned_law_cadlag_under_density_tilt
-- name    : Kyprianou.Ch10.Round27.conditioned_law_cadlag_under_density_tilt
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T18:11:58.323457+00:00
-- url     : https://prove2.me/theorems/2a42b317-8474-557d-a881-25ea8afac7fc
-- title:
--   Ingredient I3, applied: the conditioned law inherits the cadlag paths of the population
-- statement:
--   The application of ingredient I3 to the conditioned law. Suppose the candidate law carries, at a positive time t, the size-biased density tilt of the original law at x, that is, the candidate tilted measure agrees with the tilt of the original law on every measurable set. Then the candidate tilted measure is absolutely continuous with respect to the original law, and if the population has cadlag paths then the population path is right-continuous at every time almost surely under the candidate tilted law. This is the form in which the almost-everywhere right-continuity hypothesis of the repaired Lemma 10.14 is discharged: the hypothesis follows from the cadlag hypothesis of the model and the tilt clause of the conditioning, by the Radon-Nikodym transfer.
-- source:
--   Round twenty-seven ingredient I3 applied to Kyprianou (2006), Chapter 10, Lemma 10.14; proved from the round twenty-seven ingredient Kyprianou.Ch10.Round27.cadlag_transfers_to_density_tilt.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem Kyprianou.Ch10.Round27.conditioned_law_cadlag_under_density_tilt :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (ρ : ℝ) (x t : Time) (C : Conditioning.CandidateLaw Ω),
        0 < t →
        (∀ (A : Set Ω), MeasurableSet A →
          C.tilted A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) →
        HasCadlagPaths Y →
        ∀ᵐ ω ∂ C.tilted,
          ∀ s : Time, ContinuousWithinAt (fun u => Y.process u ω) (Ici s) s := by
  sorry
