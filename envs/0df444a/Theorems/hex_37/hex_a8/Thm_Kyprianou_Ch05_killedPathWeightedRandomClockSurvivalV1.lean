-- Prove2me | Theorems.hex_37.hex_a8.Thm_Kyprianou_Ch05_killedPathWeightedRandomClockSurvivalV1
-- name    : Kyprianou.Ch05.killedPathWeightedRandomClockSurvivalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T22:37:15.428739+00:00
-- url     : https://prove2.me/theorems/37a84612-8d1e-51d5-bf70-df78481b0cea
-- title:
--   Weighted exponential survival at a path-dependent clock
-- statement:
--   Independence of the killing time and the whole subordinator path gives the exponential survival factor for any measurable nonnegative path payoff at a measurable path clock. The infinite clock contributes zero.
-- source:
--   Kyprianou (2006), Exercises 5.5 and 5.8, weighted killing independence

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.killedPathWeightedRandomClockSurvivalV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (T : (NNReal → ℝ) → ENNReal) (hT : Measurable T)
    (H : (NNReal → ℝ) → ENNReal) (hH : Measurable H) :
    (∫⁻ w, if T (fun t => Y t w) < (death w : ENNReal)
      then H (fun t => Y t w) else 0 ∂P) =
      ∫⁻ f, if T f ≠ ⊤ then H f *
        ENNReal.ofReal (Real.exp (-eta * (T f).toReal)) else 0
        ∂(P.map (fun w t => Y t w)) := by sorry
