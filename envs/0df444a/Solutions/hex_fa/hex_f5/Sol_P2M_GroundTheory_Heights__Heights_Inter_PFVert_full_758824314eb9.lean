-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PFVert_full_758824314eb9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:46:09.890247+00:00
-- url     : https://prove2.me/submissions/221affe0-21b3-44fe-b916-cc3fa5fdd9b8

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_bf.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFVert_proof_4d38bcc1f8e6
import Theorems.hex_f9.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUnique_full_7fc55abaafba
import Theorems.hex_9f.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_Targets_contractMixedField_d75a7a925363
import Theorems.hex_21.hex_75.Thm_P2M_GroundTheory_Heights__Heights_geoNumStatement_fcf152c16b56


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
namespace PFVert
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.PFVert.Statement :=
  GroundTheory.Heights₂.Heights.Inter.PFVert.proof (by intros; exact GroundTheory.Heights₂.Heights.geoNumStatement _) (by intros; exact GroundTheory.Heights₂.Heights.Targets.ExistsUnique.full _ _) GroundTheory.Heights₂.Heights.Targets.contractMixedField
end PFVert
end GroundTheory.Heights₂.Heights.Inter
