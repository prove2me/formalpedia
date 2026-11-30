-- Prove2me | Theorems.hex_0c.hex_cc.Thm_PI_SwBig_GU_UWb_col
-- name    : PI.SwBig.GU.UWb_col
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:27:16.144419+00:00
-- url     : https://prove2.me/theorems/0cccb17e-0674-5b2a-9bb8-b19481e35e30
-- title:
--   GU: UWb col
-- statement:
--   The GU construction uses the UWb col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/GaussUniqMain.lean#L17-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/GaussUniqMain.lean#L17-L40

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

theorem PI.SwBig.GU.UWb_col {m : Mat k r} (hm : m ∈ UWb k r) (x y : Fin (2 * r + k + 1)) (hy : lv k r y ≠ r) :
    m x y = (1 : Mat k r) x y := by sorry
