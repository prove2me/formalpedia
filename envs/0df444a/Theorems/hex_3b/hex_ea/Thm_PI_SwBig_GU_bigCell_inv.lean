-- Prove2me | Theorems.hex_3b.hex_ea.Thm_PI_SwBig_GU_bigCell_inv
-- name    : PI.SwBig.GU.bigCell_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:06.035881+00:00
-- url     : https://prove2.me/theorems/3bea5bbd-1142-5d0b-8d8b-9fab282a9ef6
-- title:
--   GU: big Cell inv
-- statement:
--   The GU construction uses the big Cell inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L97-L105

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

theorem PI.SwBig.GU.bigCell_inv {c : Fin r → ℂ} (hc : ∀ a, c a ≠ 0) :
    (bigCell k r c 1)⁻¹ = M k r (fun y => (tv k r c (sg k r y))⁻¹) ∧
    (bigCell k r c 1)⁻¹ * bigCell k r c 1 = 1 := by sorry
