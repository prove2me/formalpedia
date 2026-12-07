-- Prove2me | Theorems.hex_39.hex_f1.Thm_Kyprianou_Ch10_Bridges_reflected_future_kernel_mean
-- name    : Kyprianou.Ch10.Bridges.reflected_future_kernel_mean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:39:49.041166+00:00
-- url     : https://prove2.me/theorems/39f14ca8-7e93-5e14-9296-6bb1afedbb3d
-- title:
--   The original reflected future kernel integrates to the passage transform
-- statement:
--   Use deterministic future-path independence with the observation and event indicator in the history. For every observed state, the same-law reflected upward transform evaluates the inner integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem Kyprianou.Ch10.Bridges.reflected_future_kernel_mean {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (T : Mechanism.Parameters) (hk : T.killing = 0) (hg : MechanismGrows T)
    (hψ : ∀ θ : Time, L.ψ (θ : ℝ) = Mechanism.psi T θ)
    (q t : Time) (hq : 0 < q) (Z : Ω → Time) (C : Set Ω)
    (hZ : Measurable[F t] Z) (hC : MeasurableSet[F t] C) :
    let V := fun w u => L.X (t+u) w - L.X t w
    let R := fun (z : Time) (v : Time → ℝ) =>
      sInf ((fun a : ℚ => (Real.toNNReal (a : ℝ) : Mass)) ''
        {a : ℚ | (z : ℝ) < v (Real.toNNReal (a : ℝ))})
    (∫⁻ w in C, 1 - expNegMass q (R (Z w) (V w)) ∂P) =
      ∫⁻ w in C, 1 - expNegMass (Progeny.rightInverse (Mechanism.psi T) q).toNNReal (Z w : Mass) ∂P := by sorry
