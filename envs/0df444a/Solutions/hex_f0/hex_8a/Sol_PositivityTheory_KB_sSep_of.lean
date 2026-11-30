-- Prove2me | solution 1 for PositivityTheory.KB.sSep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:48:34.56029+00:00
-- url     : https://prove2.me/submissions/aaa0e140-6263-4a9d-af90-97f4872e5f8e

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_27.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_EvhEqSum
import Definitions.hex_e0.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SeparationCase_SSepOf
import Theorems.hex_68.hex_c3.Thm_PositivityTheory_KB_sSep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB
open ChainCochainPairing
namespace PositivityTheory.KB
theorem _root_.solution : SChain → SSep := fun _ => sSep
end PositivityTheory.KB
