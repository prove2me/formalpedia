-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.jump_atom_bounded_by_counting_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:18:02.389205+00:00
-- url     : https://prove2.me/submissions/572e3eb9-7dd5-496a-8c72-75345b0a47ea

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (A : Set α) (hA : MeasurableSet A)
    (j : α → β) (hj : Measurable j) (g : β → ℝ≥0∞) (hg : Measurable g)
    (t : α) (ht : t ∈ A) :
    g (j t) ≤ ∫⁻ y, g y ∂((Measure.count.restrict A).map j) := by
  rw [lintegral_map hg hj]
  have hle : ({t} : Set α) ⊆ A := singleton_subset_iff.mpr ht
  have H := Measure.restrict_mono hle (le_refl (Measure.count : Measure α))
  have hsingle : (Measure.count : Measure α).restrict {t} = Measure.dirac t := by
    rw [Measure.restrict_singleton, Measure.count_singleton, one_smul]
  rw [hsingle] at H
  exact (lintegral_dirac' t (hg.comp hj)).symm.le.trans (lintegral_mono' H le_rfl)
