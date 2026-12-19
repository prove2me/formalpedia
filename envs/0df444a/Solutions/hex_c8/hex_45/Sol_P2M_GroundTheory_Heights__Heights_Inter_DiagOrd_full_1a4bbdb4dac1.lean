-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagOrd_full_1a4bbdb4dac1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:50:32.762916+00:00
-- url     : https://prove2.me/submissions/d43b6582-3a6f-4c68-837d-a63af212b9de

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_f6.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagOffUnit_full_475b5da09798
import Theorems.hex_44.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagOrdOne_full_a906f0a36e5f
import Theorems.hex_8b.hex_93.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRelevant_full_7a49af2523e1
import Theorems.hex_ea.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagOrd_proof_97d006bd705e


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
namespace DiagOrd
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.DiagOrd.Statement :=
  GroundTheory.Heights₂.Heights.Inter.DiagOrd.proof GroundTheory.Heights₂.Heights.Inter.DiagOffUnit.full GroundTheory.Heights₂.Heights.Inter.DiagOrdOne.full GroundTheory.Heights₂.Heights.Inter.DiagRelevant.full
end DiagOrd
end GroundTheory.Heights₂.Heights.Inter
