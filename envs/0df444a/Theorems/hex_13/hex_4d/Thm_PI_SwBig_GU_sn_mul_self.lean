-- Prove2me | Theorems.hex_13.hex_4d.Thm_PI_SwBig_GU_sn_mul_self
-- name    : PI.SwBig.GU.sn_mul_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:21:15.412517+00:00
-- url     : https://prove2.me/theorems/134dceac-98fb-4455-8330-ac247e005118
-- title:
--   GU: sn mul self
-- statement:
--   The GU construction uses the sn mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L43-L44

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.SwBig PI.SwBig.GU
variable {k r : ℕ}

theorem PI.SwBig.GU.sn_mul_self (i : Fin (2 * r + k + 1)) : sn k r i * sn k r i = 1 := by sorry
