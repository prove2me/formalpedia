-- Prove2me | Theorems.hex_26.hex_cc.Thm_Kyprianou_Ch10_LampertiRepair_compensated_encoded_path_has_genuine_increment_kernel
-- name    : Kyprianou.Ch10.LampertiRepair.compensated_encoded_path_has_genuine_increment_kernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:29:09.455406+00:00
-- url     : https://prove2.me/theorems/26ccf832-1c4e-5152-856f-4c1c98e67d9d
-- title:
--   Compensated encoded-path tests identify the actual surviving Lévy increment kernel
-- statement:
--   Solve the exponential expectation on each earlier event, cancel the earlier level by reciprocal weighting, and identify the finite surviving increment measure.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.compensated_encoded_path_has_genuine_increment_kernel {Ω ξ : Type} [m : MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) [IsFiniteMeasure P] (V : Time → Ω → ℝ × ℝ)
    (hV : Measurable (fun u : Time × Ω => V u.1 u.2))
    (hSurv : ∀ a b : Time, a ≤ b → {w | (V b w).2 = 0} ⊆ {w | (V a w).2 = 0})
    (X : Levy.PositiveJumpPaths ξ) (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (a b : Time) (hab : a ≤ b)
    (A : Set Ω)
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun w : Ω => fun i : {i : Time // i ≤ a} => V i.1 w) inferInstance] A)
    (hWork : ∀ q : Time, 0 < q → ∀ B : Set Ω,
      MeasurableSet[MeasurableSpace.comap
        (fun w : Ω => fun i : {i : Time // i ≤ a} => V i.1 w) inferInstance] B →
      let H (u : ℝ × Ω) :=
        if (V (Real.toNNReal u.1) u.2).2 = 0 then
          Real.exp (-((q : ℝ) * (V (Real.toNNReal u.1) u.2).1)) else 0
      (∀ s t : ℝ, Integrable H ((volume.restrict (Ioc s t)).prod (P.restrict B))) ∧
      (∀ t : ℝ, Integrable (fun w => H (t,w)) (P.restrict B)) ∧
      (∀ s ≥ (a : ℝ),
        (∫ w in B, H (s,w) - Mechanism.psi T q * (∫ t in (a : ℝ)..s, H (t,w)) ∂P) =
          ∫ w in B, H (a,w) ∂P)) :
    Measure.map (fun w => (V b w).1 - (V a w).1) (P.restrict (A ∩ {w | (V b w).2 = 0})) =
      P (A ∩ {w | (V a w).2 = 0}) •
        Measure.map (X.path (b-a)) ((X.law 0).restrict {w | (↑(b-a) : Mass) < ζ w}) := by sorry
