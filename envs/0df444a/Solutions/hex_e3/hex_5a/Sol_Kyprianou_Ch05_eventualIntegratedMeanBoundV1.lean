-- Prove2me | solution 1 for Kyprianou.Ch05.eventualIntegratedMeanBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:28:08.797218+00:00
-- url     : https://prove2.me/submissions/01eb002f-e119-4036-a3ec-3bb1c2703cb8

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
theorem solution
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : ℝ → ℝ → ℝ≥0∞)
    (hF : ∀ U, Measurable (F U)) (hb : ∀ U y, F U y ≤ 1)
    (a b : ℝ≥0∞) (hab : a < b)
    (hsmall : ∀ᵐ y ∂μ, ∃ R : ℝ, ∀ U : ℝ, R ≤ U → F U y ≤ a) :
    ∃ R : ℝ, ∀ U : ℝ, R ≤ U → (∫⁻ y, F U y ∂μ) ≤ b := by
  classical
  by_contra hn
  push_neg at hn
  choose U hU hbad using fun n : ℕ => hn (n : ℝ)
  let G (n : ℕ) (y : ℝ) := F (U n) y
  have hlow : b ≤ limsup (fun n => ∫⁻ y, G n y ∂μ) atTop := by
    rw [limsup_eq_iInf_iSup_of_nat]
    apply le_iInf
    intro n
    exact (hbad n).le.trans (le_iSup_of_le n (le_iSup_of_le le_rfl le_rfl))
  have hupper : ∀ᵐ y ∂μ, limsup (fun n => G n y) atTop ≤ a := by
    filter_upwards [hsmall] with y hy
    obtain ⟨R, hR⟩ := hy
    obtain ⟨N, hN⟩ := exists_nat_gt R
    rw [limsup_eq_iInf_iSup_of_nat]
    apply iInf_le_of_le N
    refine iSup_le fun n => iSup_le fun hn => ?_
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact hR (U n) (hN.le.trans (hcast.trans (hU n)))
  have hfatou := limsup_lintegral_le (μ := μ) (f := G)
    (fun _ => 1) (fun n => hF (U n))
    (fun n => Eventually.of_forall (hb (U n))) (by simp)
  have hlast : (∫⁻ y, limsup (fun n => G n y) atTop ∂μ) ≤ a := by
    calc
      _ ≤ ∫⁻ _ : ℝ, a ∂μ := lintegral_mono_ae hupper
      _ = a := by simp
  exact (not_le_of_gt hab) (hlow.trans (hfatou.trans hlast))

