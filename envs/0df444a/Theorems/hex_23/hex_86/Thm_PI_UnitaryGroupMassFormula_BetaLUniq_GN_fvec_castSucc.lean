-- Prove2me | Theorems.hex_23.hex_86.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_castSucc
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.GN.fvec_castSucc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:54:09.312684+00:00
-- url     : https://prove2.me/theorems/2386c79c-ecce-5008-8bbe-7fa989eecdbc
-- title:
--   GN: fvec cast Succ
-- statement:
--   The GN construction uses the fvec cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L95-L96

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.GN
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.UnitaryGroupMassFormula.BetaLUniq.GN.fvec_castSucc {T : E} (F : FlagG S r T) (i : Fin r) : F.fvec i.castSucc = F.e i := by sorry
