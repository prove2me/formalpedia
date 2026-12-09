-- Prove2me | solution 1 for Noba2021.Bridges.cashDifferenceExpectedBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:42:14.424151+00:00
-- url     : https://prove2.me/submissions/221274bd-7b11-4852-945c-0cd938dcf3af

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7d.hex_13.Thm_Noba2021_Bridges_cashDifferenceBound
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : ℝ≥0 → Ω → ℝ) (q e : ℝ) (hq : 0 ≤ q)
    (h : ∀ᵐ ω ∂P, Monotone (fun t => B t ω) ∧ 0 ≤ B 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t) ∧
      Monotone (fun t => A t ω-B t ω) ∧ (∀ t, A t ω-B t ω ∈ Icc 0 e)) :
    let a := ∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P
    let b := ∫⁻ ω, discountedIntegral q (fun t => B t ω) ∂P
    b ≤ a ∧ a ≤ b + ENNReal.ofReal e := by
  dsimp only
  have hh (ω : Ω) (ho : Monotone (fun t => B t ω) ∧ 0 ≤ B 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t) ∧
      Monotone (fun t => A t ω-B t ω) ∧ (∀ t, A t ω-B t ω ∈ Icc 0 e)) :=
    Noba2021.Bridges.cashDifferenceBound (fun t => A t ω) (fun t => B t ω)
      ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1 q e hq ho.2.2.2.2.1 ho.2.2.2.2.2
  constructor
  · exact lintegral_mono_ae (h.mono (fun ω ho => (hh ω ho).1))
  · calc
      _ ≤ ∫⁻ ω, discountedIntegral q (fun t => B t ω) + ENNReal.ofReal e ∂P :=
        lintegral_mono_ae (h.mono (fun ω ho => (hh ω ho).2))
      _ = _ := by rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
