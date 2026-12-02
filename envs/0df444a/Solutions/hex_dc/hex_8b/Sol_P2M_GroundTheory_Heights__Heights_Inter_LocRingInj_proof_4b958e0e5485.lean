-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_LocRingInj_proof_4b958e0e5485
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T16:57:53.987557+00:00
-- url     : https://prove2.me/submissions/e1fbdaf5-e032-43ee-a3d1-bda119c1da93

import Mathlib
import Definitions.hex_1f.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StLocRingInj
import Definitions.hex_ab.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingLocal
import Definitions.hex_34.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingFrac
import Definitions.hex_7d.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LogCardLocIdealUnitMul
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_c8.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingInj
import Theorems.hex_95.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingInj_le_of_locRing_eq_a9dd9a864b28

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
namespace GroundTheory.Heights₂.Heights.Inter
namespace LocRingInj
theorem _root_.solution : LocRingInj.Statement := by
  intro K _ ι _ P W W' hP hW hW' hPW hPW' heq
  exact le_antisymm (LocRingInj.le_of_locRing_eq hP hW hW' hPW hPW' heq)
    (LocRingInj.le_of_locRing_eq hP hW' hW hPW' hPW heq.symm)
end LocRingInj
end GroundTheory.Heights₂.Heights.Inter
