-- Prove2me | Theorems.hex_14.hex_04.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_positive_markov_kernel
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_positive_markov_kernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:00:52.031384+00:00
-- url     : https://prove2.me/theorems/1404b613-6fea-516f-ba0e-3f1e683b319c
-- title:
--   The actual forward Lamperti path has its Markov kernel on every positive finite observation
-- statement:
--   The stopped original history, independent original future and exponential residual decode into the conditional population transition at its observed current state.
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

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_positive_markov_kernel {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (F : Filtration Time m) (hF : ∀ t, F t = levyNaturalPast X t)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T)
    (x : Time) (hx : 0 < x) (s t : Time)
    (A : Set Ω) (B : Set Mass) (hB : MeasurableSet B)
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun w (r : {a : Time // a ≤ s}) => lampertiForward X kill w r.1) inferInstance] A) :
    let Y := fun t w => lampertiForward X kill w t
    let L := A ∩ {w | Y s w ∈ Ioo (0 : Mass) ⊤}
    (X.law (x : ℝ)) (L ∩ {w | Y (s+t) w ∈ B}) =
      ∫⁻ w in L, ((X.law ((Y s w).toNNReal : ℝ)).map (Y t)) B ∂X.law (x : ℝ) := by
  sorry
