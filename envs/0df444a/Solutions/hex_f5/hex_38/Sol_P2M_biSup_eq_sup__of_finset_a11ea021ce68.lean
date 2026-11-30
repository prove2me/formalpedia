-- Prove2me | solution 1 for P2M_biSup_eq_sup__of_finset_a11ea021ce68
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:52:08.817923+00:00
-- url     : https://prove2.me/submissions/26cda58a-ca64-4602-9632-1e0c4ec28955

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
omit [PseudoMetricSpace A]
theorem _root_.solution {T : Finset A} (hT : T.Nonempty) (f : A → ℝ)
    (h_nonneg : ∃ t ∈ T, 0 ≤ f t) :
    ⨆ t ∈ T, f t = T.sup' hT f := by
  have h_sSup : sSup (∅ : Set ℝ) = 0 := Real.sSup_empty
  have h_cond : ∃ x ∈ T, sSup ∅ ≤ f x := by
    obtain ⟨t, ht, hft⟩ := h_nonneg
    exact ⟨t, ht, h_sSup ▸ hft⟩
  have h_image_ne : (T.image f).Nonempty := hT.image f
  have h := Finset.ciSup_eq_max'_image f h_cond h_image_ne
  rw [h, Finset.max'_eq_sup', Finset.sup'_image]
  simp only [Function.comp_def, id]
