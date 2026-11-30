-- Prove2me | Theorems.hex_08.hex_68.Thm_PI_SwBig_GU_UWb_supp
-- name    : PI.SwBig.GU.UWb_supp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:03.284154+00:00
-- url     : https://prove2.me/theorems/0868e98a-cbec-4a9d-9056-9528eeb0a9b7
-- title:
--   GU: UWb supp
-- statement:
--   The GU construction uses the UWb supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/GaussUniqMain.lean#L91-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/GaussUniqMain.lean#L91-L100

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

theorem PI.SwBig.GU.UWb_supp {m : Mat k r} (hm : m ∈ UWb k r) : Supp m (fun a b => a = b) := by sorry
