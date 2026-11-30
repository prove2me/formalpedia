-- Prove2me | solution 1 for P2M_PI_AmpOrbQuot_n__S_d390d6624701
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:46:11.555804+00:00
-- url     : https://prove2.me/submissions/bc95fa87-6f2b-4623-991f-85e3c1d5075c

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
theorem _root_.solution {i : Fin (2 * r + k + 1)} (h : r + k < i.val) : nβ k r i = r + 1 := by
  unfold nβ
  split_ifs <;> omega
end PI.AmpOrbQuot
