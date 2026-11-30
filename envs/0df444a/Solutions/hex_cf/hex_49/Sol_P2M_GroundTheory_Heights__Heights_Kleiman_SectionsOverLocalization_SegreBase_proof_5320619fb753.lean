-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreBase_proof_5320619fb753
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:06:03.002945+00:00
-- url     : https://prove2.me/submissions/ded23aef-8880-402f-96e3-23726c68f09e

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Theorems.hex_e8.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreVec_ne_zero_238326348728
import Theorems.hex_90.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_segreJoin_5c3be0c3073f
import Theorems.hex_07.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_segreJoin_e83f0d1a05f3
import Theorems.hex_e1.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_segreJoin_le_9af570fabf4e
import Theorems.hex_fb.hex_41.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_le_modelPts_segreJoin_7b16056036da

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
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace SegreBase
theorem _root_.solution : SegreBase.Statement := by
  intro S _ K _ _ ι _ Ω _ _ y hy
  refine ⟨⟨?_, ?_⟩, secOver_segreJoin y, generatesOver_segreJoin y⟩
  · rintro (⟨⟩ | k)
    · exact ⟨fun k => (hy k).choose, segreVec_ne_zero y fun k => (hy k).choose_spec⟩
    · exact hy k
  · exact Set.Subset.antisymm (modelPts_segreJoin_le y) (le_modelPts_segreJoin y)
end SegreBase
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
