-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_RegularityLocalPrime_full_c4fb53567639
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T23:47:26.126174+00:00
-- url     : https://prove2.me/submissions/5e75166b-e3cb-4e84-808a-95f27d62c9fe

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_e0.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityOrder_full_ab8d3b47d003
import Theorems.hex_da.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityLocalPrime_proof_90eab2164a2d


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
namespace RegularityLocalPrime
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.RegularityLocalPrime.Statement :=
  GroundTheory.Heights₂.Heights.Inter.RegularityLocalPrime.proof GroundTheory.Heights₂.Heights.Inter.RegularityOrder.full
end RegularityLocalPrime
end GroundTheory.Heights₂.Heights.Inter
