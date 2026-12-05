-- Prove2me | Theorems.hex_27.hex_5f.Thm_PI_AprimeInfW_pushCont_of_compact
-- name    : PI.AprimeInfW.pushCont_of_compact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:57:32.356361+00:00
-- url     : https://prove2.me/theorems/275fe66a-9f1b-5946-a5b1-71315847e19c
-- title:
--   Aprime Inf W: push Cont of compact
-- statement:
--   The Aprime Inf W construction uses the push Cont of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ConstFin.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ConstFin.lean#L12-L13

import Mathlib
import Definitions.hex_cb.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstTestOfPolarWh
import Definitions.hex_0e.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WittInfHolds
import Definitions.hex_e1.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW

theorem PI.AprimeInfW.pushCont_of_compact (hH : MassDataMassesW.HinfCompact) : PushCont := by sorry
