-- Prove2me | solution 1 for GlobalTheory.T.flowOrbitFirstMinimum_of_isotropicFlowMajorant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:48:16.582549+00:00
-- url     : https://prove2.me/submissions/944a339f-2f4a-475e-bf90-42d6484cba05

import Mathlib
import Definitions.hex_07.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlowOrbitFirstMinimumOfIsotropicFlowMajorant
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_88.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlowOrbitFirstMinimumOfIsotropicFlowMajorantStatement
import Theorems.hex_e1.hex_41.Thm_GlobalTheory_CuspFrom_OrbitThick_orbitThick_of_flowMaj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : FlowMajSt → OrbitThickSt := by
  first | exact @GlobalTheory.CuspFrom.OrbitThick.orbitThick_of_flowMaj | exact GlobalTheory.CuspFrom.OrbitThick.orbitThick_of_flowMaj | (intros; apply GlobalTheory.CuspFrom.OrbitThick.orbitThick_of_flowMaj <;> assumption)
end _root_.GlobalTheory.T
