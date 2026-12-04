-- Prove2me | Theorems.hex_31.hex_14.Thm_P2M_PI_AprimeInfW_exp_neg_mul_exp__8d02173b66db
-- name    : P2M_PI_AprimeInfW_exp_neg_mul_exp__8d02173b66db
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:39.436895+00:00
-- url     : https://prove2.me/theorems/31140fd5-0aef-5d69-9dbe-941a4ffd7164
-- title:
--   P2 M PI Aprime Inf W exp neg mul exp  8d02173b66db: P2 M PI Aprime Inf W exp neg mul exp  8d02173b66db
-- statement:
--   The P2 M PI Aprime Inf W exp neg mul exp  8d02173b66db construction uses the P2 M PI Aprime Inf W exp neg mul exp  8d02173b66db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PlaceV.lean#L181-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PlaceV.lean#L181-L184

import Mathlib
import Definitions.hex_75.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceCh
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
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
open MeasureTheory Topology Filter Metric Set Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Matrix
variable {n : ℕ}
set_option backward.isDefEq.respectTransparency false

theorem P2M_PI_AprimeInfW_exp_neg_mul_exp__8d02173b66db {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.exp (-M) * NormedSpace.exp M = 1 := by sorry

alias «PI».«AprimeInfW».«exp_neg_mul_exp'» := P2M_PI_AprimeInfW_exp_neg_mul_exp__8d02173b66db
