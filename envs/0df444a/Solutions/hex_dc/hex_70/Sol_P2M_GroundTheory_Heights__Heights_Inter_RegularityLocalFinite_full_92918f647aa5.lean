-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_RegularityLocalFinite_full_92918f647aa5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:45:18.955178+00:00
-- url     : https://prove2.me/submissions/28186dd9-0a6d-402e-a315-b286e1cd952e

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_e2.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalDimension_holds_full_656d7a75b84a
import Theorems.hex_aa.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityLocalFinite_proof_d17acf43a9fe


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
namespace RegularityLocalFinite
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.RegularityLocalFinite.Statement :=
  GroundTheory.Heights₂.Heights.Inter.RegularityLocalFinite.proof GroundTheory.Heights₂.Heights.Inter.regularityLocalDimension_holds.full
end RegularityLocalFinite
end GroundTheory.Heights₂.Heights.Inter
