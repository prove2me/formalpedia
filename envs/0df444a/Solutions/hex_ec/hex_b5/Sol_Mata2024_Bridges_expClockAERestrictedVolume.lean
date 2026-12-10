-- Prove2me | solution 1 for Mata2024.Bridges.expClockAERestrictedVolume
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:59:04.494965+00:00
-- url     : https://prove2.me/submissions/caf87711-fa57-437b-ac88-fd510ed0fe0c

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (q : ℝ) (hq : 0<q) (p : ℝ→Prop) :
    (∀ᵐ t ∂expMeasure q,p t) ↔ ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),p t := by
  have he : {t : ℝ | exponentialPDF q t ≠ 0} = Ici (0:ℝ) := by
    ext t
    change exponentialPDF q t ≠ 0 ↔ 0 ≤ t
    rcases lt_or_ge t 0 with h|h
    · simp [exponentialPDF_of_neg h,h.not_ge]
    · rw [exponentialPDF_of_nonneg h]
      exact iff_of_true (ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hq (Real.exp_pos _)))) h
  change (∀ᵐ t ∂(volume : Measure ℝ).withDensity (exponentialPDF q),p t) ↔ _
  have hm : Measurable (exponentialPDF q) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal q)
  rw [ae_withDensity_iff_ae_restrict hm,he]
