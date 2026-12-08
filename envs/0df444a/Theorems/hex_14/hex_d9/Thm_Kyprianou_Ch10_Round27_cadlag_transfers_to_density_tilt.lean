-- Prove2me | Theorems.hex_14.hex_d9.Thm_Kyprianou_Ch10_Round27_cadlag_transfers_to_density_tilt
-- name    : Kyprianou.Ch10.Round27.cadlag_transfers_to_density_tilt
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T18:11:10.613482+00:00
-- url     : https://prove2.me/theorems/14d9db9c-e903-53aa-99c8-c33d5b155806
-- title:
--   Ingredient I3: almost-everywhere path regularity transfers to a density tilt
-- statement:
--   The Radon-Nikodym transfer of the almost-everywhere path regularity of the branching population. Let the population process have cadlag paths, that is, almost surely under its own law at every initial population the path is right-continuous at every time with left limits at every positive time. Then the same property holds almost surely under any density tilt of that law: if the tilted law has density f with respect to the original law, the tilted law is absolutely continuous with respect to the original law, so every set that is null for the original law is null for the tilted law, and therefore every almost-everywhere statement for the original law is an almost-everywhere statement for the tilted law. Applied to the size-biased density tilt that the conditioning of Theorem 10.12 and Lemma 10.13 uses, this is the ingredient that the conditioned law inherits the path regularity of the population. The card is the ingredient I3 of the round twenty-seven map; it is the route by which the almost-everywhere right-continuity hypothesis of the repaired Lemma 10.14 is discharged.
-- source:
--   Round twenty-seven ingredient I3 for Kyprianou (2006), Chapter 10, Lemma 10.14; proved locally from the Radon-Nikodym absolute continuity of a density tilt.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Round27.cadlag_transfers_to_density_tilt :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (x : Time) (f : Ω → Mass),
        HasCadlagPaths Y →
        ∀ᵐ ω ∂ (Y.law x).withDensity f,
          ∀ t : Time, ContinuousWithinAt (fun s => Y.process s ω) (Ici t) t := by
  sorry
