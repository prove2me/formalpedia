-- Prove2me | solution 1 for Noba2021.Bridges.stoppedCompetingExitDiscountFactor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:45:38.064152+00:00
-- url     : https://prove2.me/submissions/aa175d88-d748-4fb5-b4e3-c5995b414b89

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_07.hex_31.Thm_Noba2021_Bridges_stoppedFutureDiscountFactor
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ σ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ)
    (q : ℝ) (hq : 0 < q)
    (G : (ℝ≥0 → ℝ) → ℝ) (hG : Measurable G) :
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    (∫ ω, (if τ ω < σ ω then disc q (τ ω) else 0) *
        G (fun u => M.X (s ω+u) ω-M.X (s ω) ω) ∂P) =
      (∫ ω, if τ ω < σ ω then disc q (τ ω) else 0 ∂P) *
        ∫ ω, G (fun u => M.X u ω) ∂P := by
  dsimp only
  let H (ω : Ω) := if τ ω < σ ω then disc q (τ ω) else 0
  let S := {ω | τ ω ≠ ⊤}
  have hEvent : MeasurableSet[hτ.measurableSpace] {ω | τ ω < σ ω} := by
    have HH := (IsStoppingTime.measurableSet_stopping_time_le hσ hτ).compl
    simpa only [compl_setOf,not_le] using HH
  have hMeas : Measurable[hτ.measurableSpace] H :=
    Measurable.ite hEvent ((Noba2021.Bridges.discountContinuous q hq).measurable.comp hτ.measurable)
      measurable_const
  have J := Noba2021.Bridges.stoppedFutureDiscountFactor M τ hτ H hMeas G hG
  have hnull (ω : Ω) (hω : ω ∉ S) : H ω = 0 := by
    have hs : τ ω = ⊤ := by by_contra ht; exact hω ht
    simp only [H,hs,not_top_lt,if_false]
  dsimp only at J
  have h1 : (∫ ω in S, H ω ∂P) = ∫ ω, H ω ∂P :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hnull
  have h2 : (∫ ω in S, H ω * G (fun u => M.X ((τ ω).untopD 0+u) ω-M.X ((τ ω).untopD 0) ω) ∂P) =
      ∫ ω, H ω * G (fun u => M.X ((τ ω).untopD 0+u) ω-M.X ((τ ω).untopD 0) ω) ∂P := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro ω hω
    rw [hnull ω hω,zero_mul]
  change (∫ ω in S, H ω * G (fun u => M.X ((τ ω).untopD 0+u) ω-M.X ((τ ω).untopD 0) ω) ∂P) =
      (∫ ω in S, H ω ∂P) * ∫ ω, G (fun u => M.X u ω) ∂P at J
  rwa [h1,h2] at J
