-- Prove2me | Theorems.hex_1b.hex_c2.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_live_future_kernel_product
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_live_future_kernel_product
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:01:30.409873+00:00
-- url     : https://prove2.me/theorems/1bc2c2f9-1d8c-5275-aa30-aac29d74ab05
-- title:
--   The actual live stopped history factors from the future right-continuous path and residual clock
-- statement:
--   Lift the whole raw product to right-continuous paths and keep the original live marginal as the history factor.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_live_future_kernel_product {Ω S : Type} [m : MeasurableSpace Ω] [MeasurableSpace S]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (x : ℝ) (u : Mass) (F : Filtration Time m) (hF : ∀ t, F t = levyNaturalPast X t)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T)
    (hθ : IsStoppingTime F.rightCont (fun w => Clock.inverse (Clock.reciprocal X.path w) u))
    (B : Set Ω) (H : Ω → S) (hB : MeasurableSet[hθ.measurableSpace] B)
    (hH : Measurable[hθ.measurableSpace] H)
    (shiftRight : ∀ (w : Ω) (a r : Time),
      ContinuousWithinAt (fun t => X.path a w - X.path (a+t) w) (Ici r) r) :
    let C := {g : Time → ℝ | ∀ r : Time, ContinuousWithinAt g (Ici r) r}
    let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
    let V (w : Ω) : C := ⟨fun t => X.path (θ w).toNNReal w - X.path ((θ w).toNNReal+t) w,
      shiftRight w (θ w).toNNReal⟩
    let Z (w : Ω) : C := ⟨fun t => X.path 0 w - X.path t w,
      fun t => tendsto_const_nhds.sub (hX.1 w t)⟩
    let H' := fun w => ((θ w).toNNReal,H w)
    let K := fun w => kill w - ((θ w).toNNReal : Mass)
    let P := X.law x
    let Q := P.map Z
    let R := P.restrict (B ∩ {w | θ w ≠ ⊤})
    let R' := R.restrict {w | ((θ w).toNNReal : Mass) < kill w}
    R'.map (fun w => (H' w,(V w,K w))) =
      (R'.map H').prod (Q.prod (P.map kill)) := by
  sorry
