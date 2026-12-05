-- Prove2me | Theorems.hex_01.hex_24.Thm_PI_AprimeInfW_pushInf_of_pushLFin_of_orbUniq_of_constTest
-- name    : PI.AprimeInfW.pushInf_of_pushLFin_of_orbUniq_of_constTest
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:32:12.17414+00:00
-- url     : https://prove2.me/theorems/0124db66-8f98-5e30-a1da-9804af59a39d
-- title:
--   Aprime Inf W: push Inf of push LFin of orb Uniq of const Test
-- statement:
--   The Aprime Inf W construction uses the push Inf of push LFin of orb Uniq of const Test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PushTop.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PushTop.lean#L10-L11

import Mathlib
import Definitions.hex_5f.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DetNZHolds
import Definitions.hex_e7.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SdTestC
import Definitions.hex_cf.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_AprimeInfOfLeaves
import Definitions.hex_30.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushTop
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

theorem PI.AprimeInfW.pushInf_of_pushLFin_of_orbUniq_of_constTest (hL : PushLFin) (hU : OrbUniq) (hC : ConstTest) : PushInf := by sorry
