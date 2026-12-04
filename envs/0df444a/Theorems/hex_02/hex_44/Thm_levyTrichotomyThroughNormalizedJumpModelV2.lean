-- Prove2me | Theorems.hex_02.hex_44.Thm_levyTrichotomyThroughNormalizedJumpModelV2
-- name    : levyTrichotomyThroughNormalizedJumpModelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:00:48.589281+00:00
-- url     : https://prove2.me/theorems/02449014-ba86-54e0-b7d9-569e6ae28c58
-- title:
--   Normalized marked-jump model transfers both drifts and oscillation to a Lévy process
-- statement:
--   Given a right-continuous equal-law model with a cofinal jump count, eventual positive time scaling, and bounded normalized remainder, the negative drift, positive drift, and two-sided large-crossing alternatives for normalized jump sums yield the three corresponding continuous-time alternatives.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.2; deterministic clock transfer and rational law identification

import Theorems.hex_de.hex_e5.Thm_poissonClockNormalizedGrowthTransferV2
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Field
open MeasureTheory Filter Set Kyprianou.Ch07
open scoped NNReal Topology
set_option autoImplicit false

theorem levyTrichotomyThroughNormalizedJumpModelV2
    {Omega Xi : Type} [MeasurableSpace Omega] [MeasurableSpace Xi]
    (P : Measure Omega) (Q : Measure Xi) (X : NNReal → Omega → Real) (Y : NNReal → Xi → Real)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hXrc : ∀ᵐ w ∂ P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hYrc : ∀ᵐ w ∂ Q, ∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (hLaw : P.map (fun w t => X t w) = Q.map (fun w t => Y t w))
    (A : Nat → Xi → Real) (hModel : ∀ᵐ w ∂ Q,
      ∃ (N : NNReal → Nat) (T : Nat → NNReal) (g r : NNReal → Real) (c K : Real),
        0<c ∧ Tendsto N atTop atTop ∧ Tendsto T atTop atTop ∧ (∀ n, N (T n) = n) ∧
        (∀ᶠ t in atTop, c ≤ g t) ∧ (∀ᶠ t in atTop, |r t| ≤ K) ∧
        ∀ t, Y t w/(t:Real) = g t * A (N t) w + r t) :
    ((∀ᵐ w ∂ Q, Tendsto (fun n => A n w) atTop atBot) → DriftsToNegInfinity P X) ∧
    ((∀ᵐ w ∂ Q, Tendsto (fun n => A n w) atTop atTop) → DriftsToPosInfinity P X) ∧
    ((∀ᵐ w ∂ Q, (∀ B : Real, ∀ k : Nat, ∃ n≥k, B < A n w) ∧
        (∀ B : Real, ∀ k : Nat, ∃ n≥k, A n w < B)) → OscillatesAtInfinity P X) := by
  sorry
