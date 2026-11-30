-- Prove2me | Theorems.hex_45.hex_9c.Thm_PI_SwBig_GU_Supp_conjT
-- name    : PI.SwBig.GU.Supp.conjT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:01.159195+00:00
-- url     : https://prove2.me/theorems/459ce960-6e94-5730-8147-a8cc3bb7da43
-- title:
--   Supp: conj T
-- statement:
--   The Supp construction uses the conj T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L131-L133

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

theorem PI.SwBig.GU.Supp.conjT {A : Mat k r} {R : ℕ → ℕ → Prop} (h : Supp A R) : Supp Aᴴ (fun a b => R b a) := by sorry
