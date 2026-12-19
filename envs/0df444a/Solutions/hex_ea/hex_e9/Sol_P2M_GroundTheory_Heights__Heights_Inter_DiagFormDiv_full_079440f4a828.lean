-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagFormDiv_full_079440f4a828
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:45:30.425483+00:00
-- url     : https://prove2.me/submissions/d2520554-9653-44fa-95fe-4bae168d08f7

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_e2.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_Inter_ChartFormsRational_full_842d1d67914c
import Theorems.hex_4f.hex_62.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagFormDiv_proof_5cc71afa969d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
namespace GroundTheory.Heights₂.Heights.Inter
namespace DiagFormDiv
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.DiagFormDiv.Statement :=
  GroundTheory.Heights₂.Heights.Inter.DiagFormDiv.proof GroundTheory.Heights₂.Heights.Inter.ChartFormsRational.full
end DiagFormDiv
end GroundTheory.Heights₂.Heights.Inter
