-- Prove2me | Theorems.hex_00.hex_9d.Thm_Kyprianou_Ch05_unkilledCreepingMomentPathKernelV1
-- name    : Kyprianou.Ch05.unkilledCreepingMomentPathKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:26:39.526053+00:00
-- url     : https://prove2.me/theorems/009dab1a-6096-477a-a08c-4df8ada23850
-- title:
--   Unkilled discounted creeping as a path-law kernel
-- statement:
--   The measurable whole-path clock and evaluation represent the unkilled discounted creeping integrand almost surely. Map the nonnegative integral to the path law and take its real value.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv)

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.unkilledCreepingMomentPathKernelV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal) (hKilled : IsKilledSubordinator P Y death 0)
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (E : (NNReal → ℝ) × NNReal → ℝ) (hEm : Measurable E)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
      ∀ t, E (f,t) = f t)
    (alpha x : ℝ) (ha : 0 ≤ alpha) (hx : 0 < x) :
    exponentialCreepingMoment P Y death alpha x =
      (∫⁻ f, if E (f,(T (x,f)).toNNReal) = x ∧ T (x,f) ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-alpha * (T (x,f)).toReal)) else 0
        ∂(P.map (fun w t => Y t w))).toReal := by sorry
