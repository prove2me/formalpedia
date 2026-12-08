-- Prove2me | solution 1 for Noba2018.Periodic.bernsteinDensityNoZeroAtom
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:44:43.075082+00:00
-- url     : https://prove2.me/submissions/4b8bdd18-75ab-4af9-aa8d-a0f7701c9847

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- An integrable Lévy-density tail cannot carry a positive constant term in
its Bernstein mixture. This establishes that all mixing frequencies are positive. -/
theorem solution (π : ℝ → ℝ) (η : Measure ℝ)
    (hπ : IntegrableOn π (Ioi 1))
    (hI : ∀ x : ℝ, 0 < x → IntegrableOn (fun t : ℝ => Real.exp (-x*t)) (Ici 0) η)
    (hrep : ∀ x > 0, π x = ∫ t in Ici (0:ℝ), Real.exp (-x*t) ∂η) :
    η {0} = 0 := by
  have hsubset : ({0} : Set ℝ) ⊆ Ici 0 := singleton_subset_iff.mpr self_mem_Ici
  have hI0 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) {0} η := by
    apply ((hI 1 zero_lt_one).mono_set hsubset).congr_fun _ (measurableSet_singleton _)
    intro t ht
    rw [eq_of_mem_singleton ht]
    simp
  have hfinite : η {0} < ⊤ := by simpa using hI0
  let c := η.real {0}
  have hle (x : ℝ) (hx : 0 < x) : c ≤ π x := by
    rw [hrep x hx]
    have he : (∫ t in ({0} : Set ℝ), Real.exp (-x*t) ∂η) = c := by simp [c, Measure.real]
    rw [← he]
    exact setIntegral_mono_set (hI x hx) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall hsubset)
  have hc : c = 0 := by
    by_contra hn
    have hc' : 0 < c := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn)
    have hi : IntegrableOn (fun _ : ℝ => c) (Ioi 1) := by
      refine hπ.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with x hx
      have hx' : 1 < x := hx
      rw [Real.norm_of_nonneg hc'.le]
      exact hle x (zero_lt_one.trans hx')
    simpa [hc'.ne', Real.volume_Ioi] using hi
  exact ((ENNReal.toReal_eq_zero_iff (η {0})).mp hc).resolve_right hfinite.ne

