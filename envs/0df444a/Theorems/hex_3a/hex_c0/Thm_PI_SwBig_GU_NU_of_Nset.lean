-- Prove2me | Theorems.hex_3a.hex_c0.Thm_PI_SwBig_GU_NU_of_Nset
-- name    : PI.SwBig.GU.NU_of_Nset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:29:58.32985+00:00
-- url     : https://prove2.me/theorems/3ac0b558-8828-574c-a847-8c3b47129df6
-- title:
--   GU: NU of Nset
-- statement:
--   The GU construction uses the NU of Nset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L182-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L182-L239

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

theorem PI.SwBig.GU.NU_of_Nset {n : Mat k r} (hn : n ∈ Nset k r) : NU n := by sorry
