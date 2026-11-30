-- Prove2me | solution 1 for P2M_PI_AmpRootCommon_h__lt_7f29f6db3140
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:52:35.077056+00:00
-- url     : https://prove2.me/submissions/23ca749b-b876-430d-8723-ed03b122a1da

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower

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
open PI PI.AmpRootCommon
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace PI.AmpRootCommon
theorem _root_.solution (i : ℕ) (hi : i < 2 * r + k + 1) : hτ k r i < 2 * r + k + 1 := by
  unfold hτ
  split_ifs <;> omega
end PI.AmpRootCommon
