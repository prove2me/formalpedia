-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesArith_full_b85766c20744
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:02:36.90217+00:00
-- url     : https://prove2.me/submissions/174cc081-e43c-4a9d-92ae-53d78072905c

import Mathlib
import Definitions.hex_f0.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwapCyclesArith
import Definitions.hex_49.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwap
import Definitions.hex_06.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NotRelevantOfDimZero
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_9d.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSwapCycles
import Theorems.hex_f3.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesArith_proof_7202fe9be9fb
import Theorems.hex_11.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_AI_length_two_generator_quotient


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
  ReciprocityTheory.ChartRestriction.G.AI.I1.SwapLoc
noncomputable section
open SwapCyclesAlt
namespace GroundTheory.Heights₂.Heights.Inter
namespace SwapCyclesArith
theorem _root_.solution : SwapCyclesArith.Statement := SwapCyclesArith.proof length_two_generator_quotient
end SwapCyclesArith
end GroundTheory.Heights₂.Heights.Inter
