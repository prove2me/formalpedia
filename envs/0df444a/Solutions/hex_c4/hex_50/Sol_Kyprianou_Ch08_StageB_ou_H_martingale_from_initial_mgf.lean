-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.ou_H_martingale_from_initial_mgf
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:58:53.00296+00:00
-- url     : https://prove2.me/submissions/3346c026-ec58-4ba6-81dd-50031089e7f2

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Martingale.Basic
import Theorems.hex_46.hex_e2.Thm_Kyprianou_Ch08_StageB_mellin_joint_integrable_from_transition_mgf
import Theorems.hex_52.hex_24.Thm_Kyprianou_Ch08_StageB_ou_H_martingale_from_conditional_mgf

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ) (y : ℝ)
    (hY : ∀ t, @Measurable Ω ℝ (F t) inferInstance (Y t))
    (h0 : ∀ᵐ w ∂P, Y 0 w = y)
    (A : ℝ → ℝ) (hA : Measurable A) (r ν : ℝ)
    (hIy : IntegrableOn (fun u : ℝ => Real.exp (u*y-A u)*u^(ν-1)) (Ioi 0))
    (hMGFI : ∀ (t : ℝ≥0) (v : ℝ), 0 < v → Integrable (fun w => Real.exp (v*Y t w)) P)
    (hCond : ∀ (s t : ℝ≥0), s ≤ t →
      ∀ (B : Set Ω), @MeasurableSet Ω (F s) B →
      ∀ v : ℝ, 0 < v →
        let c := Real.exp (-r*((t:ℝ)-(s:ℝ)))
        (∫ w in B, Real.exp (v*Y t w) ∂P) =
          Real.exp (A v-A (c*v)) * ∫ w in B, Real.exp ((c*v)*Y s w) ∂P) :
    Martingale (fun (t : ℝ≥0) w => Real.exp (-(r*ν)*(t:ℝ)) *
      (∫ v in Ioi (0 : ℝ), Real.exp (v*Y t w-A v)*v^(ν-1) ∂volume)) F P := by
  apply Kyprianou.Ch08.StageB.ou_H_martingale_from_conditional_mgf P F Y hY A hA r ν _ hCond
  intro t
  let c := Real.exp (-r*((t:ℝ)-(0 : ℝ)))
  have hc : 0 < c := Real.exp_pos _
  apply Kyprianou.Ch08.StageB.mellin_joint_integrable_from_transition_mgf P (Y t)
    ((hY t).mono (F.le t) le_rfl) A hA c y ν hc hIy
  intro v hv
  refine ⟨hMGFI t v hv,?_⟩
  have h := hCond 0 t zero_le Set.univ MeasurableSet.univ v hv
  change (∫ w in Set.univ, Real.exp (v*Y t w) ∂P) =
    Real.exp (A v-A (c*v)) * ∫ w in Set.univ, Real.exp ((c*v)*Y 0 w) ∂P at h
  simp only [setIntegral_univ] at h
  have hE : (∫ w, Real.exp ((c*v)*Y 0 w) ∂P) =
      ∫ _ : Ω, Real.exp ((c*v)*y) ∂P :=
    integral_congr_ae (h0.mono fun w hw => by
      change Real.exp ((c*v)*Y 0 w) = Real.exp ((c*v)*y)
      rw [hw])
  have hmass : P.real univ = 1 := by simp [measureReal_def]
  rw [h,hE,integral_const,hmass,one_smul,← Real.exp_add]
  congr 1
  ring
