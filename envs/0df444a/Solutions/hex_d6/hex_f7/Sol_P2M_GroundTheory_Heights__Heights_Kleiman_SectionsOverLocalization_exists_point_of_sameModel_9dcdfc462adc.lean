-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_point_of_sameModel_9dcdfc462adc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:23:39.388827+00:00
-- url     : https://prove2.me/submissions/cadc68f6-3816-47c9-9bbc-a8b514ec64f4

import Mathlib
import Definitions.hex_0e.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherSide
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_f9.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPointOfSameModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
    {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι' k) → Ω} (h : IndefiniteRowSideFullHecke.Kleiman2.SameModel S y y')
    {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (P : Ideal (chartRingOver S y c)) [hP : P.IsPrime] :
    ∃ c' : ∀ k, ι' k, (∀ k, y' ⟨k, c' k⟩ ≠ 0) ∧ ∃ P' : Ideal (chartRingOver S y' c'), P'.IsPrime ∧
      IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S y c) P = IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S y' c') P' := by
  have h' : IndefiniteRowSideFullHecke.Kleiman2.modelPts S y = IndefiniteRowSideFullHecke.Kleiman2.modelPts S y' := h
  have hz : IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S y c) P ∈ IndefiniteRowSideFullHecke.Kleiman2.modelPts S y' := by
    rw [← h']
    exact ⟨c, hc, P, hP, rfl⟩
  obtain ⟨c', hc', P', hP', hzz⟩ := hz
  exact ⟨c', hc', P', hP', hzz⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
