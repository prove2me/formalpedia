-- Prove2me | solution 1 for PI.GZeroLogBound.UnitaryGroupMassFormula.target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:26:30.553999+00:00
-- url     : https://prove2.me/submissions/2e4aa756-78bb-4506-97b9-6596b9770dff

import Mathlib
import Definitions.hex_ef.hex_c8.Def_Formalism_PeriodIntegrals_GZeroLogBound
import Definitions.hex_4e.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GeneralLinearCardBound_ZeroLogBound
import Theorems.hex_c1.hex_6e.Thm_PI_GZeroLogBound_UnitaryGroupMassFormula_zero_log_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GZeroLogBound PI.GZeroLogBound.UnitaryGroupMassFormula
open Formalism.BasicNotions
namespace PI.GZeroLogBound.UnitaryGroupMassFormula
theorem _root_.solution : PI.GZeroLogBound.Target := fun D => zero_log_bound D
end PI.GZeroLogBound.UnitaryGroupMassFormula
