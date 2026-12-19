-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_full_d59879e1ffe7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T23:47:08.452986+00:00
-- url     : https://prove2.me/submissions/c32af098-86ed-4a0c-8825-5cd7b0c9067d

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_75.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Inter_pointForm_holds_full_070f4bf1c74b
import Theorems.hex_3c.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Inter_ProjectivePointVertical_full_45ecbceff8e2
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1
import Theorems.hex_48.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_imageArith_534826b29d9e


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
namespace PushforwardProjectivePoint
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.PushforwardProjectivePoint.Statement :=
  GroundTheory.Heights₂.Heights.Inter.PushforwardProjectivePoint.proof GroundTheory.Heights₂.Heights.imageArith GroundTheory.Heights₂.Heights.Inter.pointForm_holds.full GroundTheory.Heights₂.Heights.Inter.ProjectivePointVertical.full
end PushforwardProjectivePoint
end GroundTheory.Heights₂.Heights.Inter
