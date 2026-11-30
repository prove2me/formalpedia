-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segre_diag_le_651d04624726
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:39:00.706488+00:00
-- url     : https://prove2.me/submissions/c5703e0d-be75-49c2-bbdb-116d1ccec5f8

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Theorems.hex_92.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreVec_div_mem_c120eedf40e2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (joinVec joinChart oneBlock pullDeg locIn modelPts)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (c : ∀ k, ι k) :
    chartRingOver S (segreJoin y) (segreChart c c) ≤ chartRingOver S y c := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨⟨⟨⟩ | k, i⟩, rfl⟩
  · exact segreVec_div_mem y c i
  · exact Algebra.subset_adjoin ⟨⟨k, i⟩, rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
