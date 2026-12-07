-- Prove2me | Theorems.hex_0f.hex_b6.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_levy_exponential_history_multiplier
-- name    : Kyprianou.Ch10.LampertiRepair.actual_killed_levy_exponential_history_multiplier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T17:22:10.324029+00:00
-- url     : https://prove2.me/theorems/0fb6d2f9-095e-53ba-9ce8-560709fb4cc7
-- title:
--   Exponential multiplier on the actual killed Lévy history
-- statement:
--   Combine independence of the killing time with its exponential lack of memory and the raw Lévy exponential history factor.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.actual_killed_levy_exponential_history_multiplier {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (x : ℝ) (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (s d q : Time) (B : Set ({r : Time // r ≤ s} → ℝ × ℝ)) (hB : MeasurableSet B) :
    let V (t : Time) (w : Ω) := (X.path t w, if (t : Mass) < kill w then (0 : ℝ) else 1)
    let A := {w | (fun r : {r : Time // r ≤ s} => V r.1 w) ∈ B}
    let L (t : Time) (w : Ω) : Mass :=
      if (t : Mass) < kill w then ENNReal.ofReal (Real.exp (-((q : ℝ)*X.path t w))) else 0
    (∫⁻ w in A, L (s+d) w ∂X.law x) =
      ENNReal.ofReal (Real.exp ((d : ℝ)*Mechanism.psi T q)) *
        (∫⁻ w in A, L s w ∂X.law x) := by
  sorry
