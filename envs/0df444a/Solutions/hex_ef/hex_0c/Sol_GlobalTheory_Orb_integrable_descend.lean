-- Prove2me | solution 1 for GlobalTheory.Orb.integrable_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:23:20.99413+00:00
-- url     : https://prove2.me/submissions/90d843c9-ea6c-4070-a6a3-867ca5c67a2b

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
import Definitions.hex_dc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunction
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Theorems.hex_de.hex_be.Thm_GlobalTheory_Orb_quotMeas_image_lt_top
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H : Type} [Group H] [MeasurableSpace H] (T : Subgroup H) (dt : Measure T) (dh : Measure H)
variable {T dt dh}
variable [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [BorelSpace H]
variable [LocallyCompactSpace H] [T2Space H]
variable (hT : IsClosed (T : Set H)) [dt.IsHaarMeasure] [dt.IsMulRightInvariant]
include hT
variable [SFinite dh] [dh.IsMulLeftInvariant]
namespace GlobalTheory.Orb
theorem _root_.solution [IsFiniteMeasureOnCompacts dh] {φ : H → ℂ} (hi : LeftInv T φ) (hc : Continuous φ)
    {C : Set H} (hC : IsCompact C) (h0 : ∀ x, φ x ≠ 0 → ∃ t ∈ T, t * x ∈ C) :
    Integrable (descend T φ) (quotMeas T dt dh) := by
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hc.continuousOn
  have hm := measurable_descend hi hc.measurable
  have hs : Function.support (descend T φ) ⊆ mk T '' C := fun q hq => by
    obtain ⟨t, ht, h⟩ := h0 _ hq
    exact ⟨_, h, (mk_mul ⟨t, ht⟩ _).trans (Quotient.out_eq q)⟩
  rw [← integrableOn_iff_integrable_of_support_subset (Subset.refl _)]
  refine Measure.integrableOn_of_bounded (M := M)
    ((measure_mono hs).trans_lt (quotMeas_image_lt_top hT hC)).ne hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_support hm)] with q hq
  obtain ⟨x, hx, rfl⟩ := hs hq
  rw [hi.descend_mk]
  exact hM x hx
end GlobalTheory.Orb
