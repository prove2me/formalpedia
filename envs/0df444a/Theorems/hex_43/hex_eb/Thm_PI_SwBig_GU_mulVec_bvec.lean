-- Prove2me | Theorems.hex_43.hex_eb.Thm_PI_SwBig_GU_mulVec_bvec
-- name    : PI.SwBig.GU.mulVec_bvec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:04.452372+00:00
-- url     : https://prove2.me/theorems/43ebee38-7c08-498a-9c10-6d38f6427481
-- title:
--   GU: mul Vec bvec
-- statement:
--   The GU construction uses the mul Vec bvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/GaussUniqMain.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/GaussUniqMain.lean#L13-L15

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
import Definitions.hex_c4.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_GaussUniqMain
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

theorem PI.SwBig.GU.mulVec_bvec (g : Mat k r) (i x : Fin (2 * r + k + 1)) : (g *ᵥ bvec i) x = g x i := by sorry
