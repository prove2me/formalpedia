-- Prove2me | solution 1 for PI.MultFromLatWork.multFromLat_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:04:51.765614+00:00
-- url     : https://prove2.me/submissions/06dd91ff-9ede-413f-90f3-30cf82e43f55

import Mathlib
import Definitions.hex_39.hex_07.Def_Formalism_PeriodIntegrals_LatCountG
import Definitions.hex_4d.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeMultiplicity_EncardLeOfFinset
import Theorems.hex_8b.hex_2e.Thm_PI_MultFromLatWork_multBound_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ENNReal
noncomputable section
open PI PI.MultFromLatWork
open Formalism.REAL
namespace PI.MultFromLatWork
theorem _root_.solution : PI.LatCountG.MultFromLat := fun hS I hL => multBound_of hS I hL
end PI.MultFromLatWork
