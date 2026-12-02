-- Prove2me | solution 1 for Kyprianou.Ch03.indepPastFutureRectangleIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:29:50.152358+00:00
-- url     : https://prove2.me/submissions/492017ab-f8b5-4c53-ad27-1a3fbf28a701

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem _root_.solution
    {Omega : Type} [mΩ : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (m g h : MeasurableSpace Omega)
    (hmg : m ≤ g) (hgh : g ≤ m ⊔ h) (hjoin : m ⊔ h ≤ mΩ)
    (hInd : @Indep Omega g h mΩ P)
    (A : Set Omega) (hA : MeasurableSet[g] A)
    (C D : Set Omega) (hC : MeasurableSet[m] C) (hD : MeasurableSet[h] D) :
    (∫ x in C ∩ D, (P[A.indicator (fun _ => (1 : ℝ)) | m]) x ∂P) =
      ∫ x in C ∩ D, A.indicator (fun _ => (1 : ℝ)) x ∂P  := by
  classical
  letI : MeasurableSpace Omega := mΩ
  have hm : m ≤ mΩ := hmg.trans (hgh.trans hjoin)
  have hg : g ≤ mΩ := hgh.trans hjoin
  have hh : h ≤ mΩ := le_sup_right.trans hjoin
  have hAmeas : MeasurableSet A := hg _ hA
  have hCg : MeasurableSet[g] C := hmg _ hC
  have hCmeas : MeasurableSet C := hm _ hC
  have hDmeas : MeasurableSet D := hh _ hD
  haveI : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hIA : Integrable (A.indicator (fun _ => (1 : ℝ))) P := (integrable_const (1 : ℝ)).indicator hAmeas
  have key : ∀ φ : Omega → ℝ, Measurable[g] φ → ∫ x in C ∩ D, φ x ∂P
      = (∫ x in C, φ x ∂P) * ∫ x, D.indicator (fun _ => (1 : ℝ)) x ∂P := by
    intro φ hφ
    have hU : Measurable[g] (C.indicator φ) := hφ.indicator hCg
    have hV : Measurable[h] (D.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hD
    have hind : IndepFun (C.indicator φ) (D.indicator (fun _ => (1 : ℝ))) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le hInd hU.comap_le hV.comap_le
    have hprod := hind.integral_mul_eq_mul_integral (hU.mono hg le_rfl).aestronglyMeasurable
      (hV.mono hh le_rfl).aestronglyMeasurable
    have e1 : (C.indicator φ) * (D.indicator (fun _ => (1 : ℝ))) = (C ∩ D).indicator φ := by
      ext x
      by_cases hxC : x ∈ C <;> by_cases hxD : x ∈ D <;> simp [Set.indicator, hxC, hxD]
    rw [e1] at hprod
    rw [← integral_indicator (hCmeas.inter hDmeas), hprod, integral_indicator hCmeas]
  rw [key _ ((stronglyMeasurable_condExp (m := m) (m₀ := mΩ)).mono hmg).measurable,
    key _ (measurable_const.indicator hA)]
  rw [setIntegral_condExp hm hIA hC]

