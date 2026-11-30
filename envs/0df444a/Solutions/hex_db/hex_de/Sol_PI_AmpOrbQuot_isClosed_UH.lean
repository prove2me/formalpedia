-- Prove2me | solution 1 for PI.AmpOrbQuot.isClosed_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:09:16.327807+00:00
-- url     : https://prove2.me/submissions/ce61b8e7-424a-4e8d-9e31-be6e86b81c80

import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
namespace PI.AmpOrbQuot
theorem _root_.solution : IsClosed (UH (Hpk k r)) := isClosed_eq (((continuous_id.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul
    continuous_id) continuous_const
end PI.AmpOrbQuot
