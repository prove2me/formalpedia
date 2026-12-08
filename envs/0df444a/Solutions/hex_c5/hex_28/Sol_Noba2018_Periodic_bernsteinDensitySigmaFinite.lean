-- Prove2me | solution 1 for Noba2018.Periodic.bernsteinDensitySigmaFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:44:51.210477+00:00
-- url     : https://prove2.me/submissions/cecdc0f6-896d-4263-9b43-dbb351cef50b

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (h0 : μ (Iio 0) = 0)
    (hI : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ici 0) μ) : SigmaFinite μ := by
  have hae : ∀ᵐ t ∂μ, t ∈ Ici (0:ℝ) := by
    rw [ae_iff]
    have he : {t : ℝ | t ∉ Ici (0:ℝ)} = Iio 0 := by ext t; simp [not_le]
    rw [he]
    exact h0
  have hI0 : Integrable (fun t : ℝ => Real.exp (-t)) μ := by
    rw [IntegrableOn, Measure.restrict_congr_set
      (show Ici (0:ℝ) =ᵐ[μ] (univ : Set ℝ) from eventuallyEq_univ.mpr hae), Measure.restrict_univ] at hI
    exact hI
  let S : Set (Set ℝ) := range (fun n : ℕ => Iic (n : ℝ))
  refine Measure.sigmaFinite_of_countable (S := S) (countable_range _) ?_ ?_
  · rintro s ⟨n,rfl⟩
    have hC : IntegrableOn (fun _ : ℝ => Real.exp (-(n:ℝ))) (Iic n) μ := by
      refine hI0.integrableOn.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Iic (a := (n:ℝ)))] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (neg_le_neg ht)
    simpa [Real.exp_ne_zero] using hC
  · apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_ge x
    exact mem_sUnion_of_mem (show x ∈ Iic (n : ℝ) from hn) ⟨n,rfl⟩

