-- Prove2me | Theorems.hex_3a.hex_36.Thm_P2M_PI_AprimeInfW_CVI_expR_zero__831a452e5c24
-- name    : P2M_PI_AprimeInfW_CVI_expR_zero__831a452e5c24
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:03:11.507078+00:00
-- url     : https://prove2.me/theorems/3a3616f8-e711-5ca3-8975-de7f9c1f9285
-- title:
--   P2 M PI Aprime Inf W CVI exp R zero  831a452e5c24: P2 M PI Aprime Inf W CVI exp R zero  831a452e5c24
-- statement:
--   The P2 M PI Aprime Inf W CVI exp R zero  831a452e5c24 construction uses the P2 M PI Aprime Inf W CVI exp R zero  831a452e5c24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/CayValId.lean#L162-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/CayValId.lean#L162-L168

import Mathlib
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_3d.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpTop
import Definitions.hex_a6.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayValId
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
open MeasureTheory Topology Metric Filter Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped ENNReal
open PI.AprimeInfW.CVI

theorem P2M_PI_AprimeInfW_CVI_expR_zero__831a452e5c24 {n : ℕ} (ε : Fin n → Bool) : expR ε (0 : EuclideanSpace ℝ (Fin n × Fin n × Bool)) = 1 := by sorry

alias «PI».«AprimeInfW».«CVI».«expR_zero'» := P2M_PI_AprimeInfW_CVI_expR_zero__831a452e5c24
