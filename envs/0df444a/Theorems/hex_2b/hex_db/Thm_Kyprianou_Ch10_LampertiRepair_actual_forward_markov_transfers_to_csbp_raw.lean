-- Prove2me | Theorems.hex_2b.hex_db.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_markov_transfers_to_csbp_raw
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_markov_transfers_to_csbp_raw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:00:04.527591+00:00
-- url     : https://prove2.me/theorems/2bdb8f0b-5346-56ed-80be-30c6384ed7be
-- title:
--   The actual forward Lamperti CSBP raw model has the full natural-history Markov property
-- statement:
--   The positive-start full path agrees almost surely with the original driver time change, and the constructed zero-start path stays at zero.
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

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_markov_transfers_to_csbp_raw {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (F : Filtration Time m) (hF : ∀ t, F t = levyNaturalPast X t)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T)
    (Y : CSBPRaw Ω) (hLaw : ∀ x : Time, Y.law x = X.law (x : ℝ))
    (hPath : ∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ),
      ∀ t : Time, Y.process t w = lampertiForward X kill w t)
    (hZero : ∀ᵐ w ∂Y.law 0, ∀ t : Time, Y.process t w = 0) :
    HasPathMarkov Y := by
  sorry
