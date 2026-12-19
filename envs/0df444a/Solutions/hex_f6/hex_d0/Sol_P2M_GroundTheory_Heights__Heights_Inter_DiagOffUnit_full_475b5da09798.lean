-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagOffUnit_full_475b5da09798
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:45:29.049054+00:00
-- url     : https://prove2.me/submissions/0efc7c3e-edad-4e45-bfad-349a279d18cc

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_d6.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagOffFrame_full_973c3f15e052
import Theorems.hex_1c.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagOffMinor_full_53f73ecd6e3b
import Theorems.hex_2c.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagOffUnit_proof_62d403db5b7e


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
namespace DiagOffUnit
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.DiagOffUnit.Statement :=
  GroundTheory.Heights₂.Heights.Inter.DiagOffUnit.proof GroundTheory.Heights₂.Heights.Inter.DiagOffFrame.full GroundTheory.Heights₂.Heights.Inter.DiagOffMinor.full
end DiagOffUnit
end GroundTheory.Heights₂.Heights.Inter
