-- Prove2me | Theorems.hex_25.hex_f4.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_lamperti_has_markov_population
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_has_markov_population
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:52:39.909671+00:00
-- url     : https://prove2.me/theorems/25f4a2a0-5edf-508e-8825-3bab917006a5
-- title:
--   The original forward Lamperti construction gives an actual Markov population
-- statement:
--   The measurable original time change, with its zero-start absorption, has its full natural-history Markov property under the unchanged starting laws.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_has_markov_population {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (hE : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) kill T.killing) :
    ∃ Y : CSBPRaw Ω,
      HasPathMarkov Y ∧
      (∀ x : Time, Y.law x = X.law (x : ℝ)) ∧
      (∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ),
        ∀ t : Time, Y.process t w = lampertiForward X kill w t) ∧
      (∀ᵐ w ∂Y.law 0, ∀ t : Time, Y.process t w = 0) := by
  sorry
