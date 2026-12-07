-- Prove2me | Theorems.hex_0a.hex_87.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_copy_compensated_section
-- name    : Kyprianou.Ch10.LampertiRepair.actual_killed_copy_compensated_section
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:53:14.366547+00:00
-- url     : https://prove2.me/theorems/0a878469-5a23-5343-9a16-a27d202afb87
-- title:
--   A single actual killed history event has the compensated exponential identity
-- statement:
--   Each measurable earlier-history event has the exact exponential multiplier. On the finite interval the actual joint moments make the tested compensator integrable.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_killed_copy_compensated_section {ξ : Type} [MeasurableSpace ξ]
    (X : Levy.PositiveJumpPaths ξ) (hX : Levy.HasLevyLaw X)
    (hXJ : Measurable (fun u : Time × ξ => X.path u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (hI : IndependentKilling X ζ) (hK : Killing.HasExponentialKilling (X.law 0) ζ T.killing)
    (q : Time) :
    let Q := X.law 0
    let V (t : Time) (z : ξ) :=
      if (t : Mass) < ζ z then ((X.path t z,0) : ℝ × ℝ) else (0,1)
    let G (u : ℝ × ξ) :=
      let t := Real.toNNReal u.1
      if (t : Mass) < ζ u.2 then Real.exp (-((q : ℝ) * X.path t u.2)) else 0
    ∀ a b : Time, a ≤ b →
      ∀ C : Set ξ, MeasurableSet[MeasurableSpace.comap
        (fun z : ξ => fun r : {r : Time // r ≤ a} => V r.1 z) inferInstance] C →
      (∫ z in C, G (b,z) - Mechanism.psi T q * (∫ t in (a : ℝ)..(b : ℝ), G (t,z)) ∂Q) =
        ∫ z in C, G (a,z) ∂Q := by
  sorry
