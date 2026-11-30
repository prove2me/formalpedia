-- Prove2me | Theorems.hex_2c.hex_94.Thm_PI_NRCW_stepGram
-- name    : PI.NRCW.stepGram
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:24:34.68318+00:00
-- url     : https://prove2.me/theorems/2c94330f-1a79-5e7d-bd71-ae6ee1c018db
-- title:
--   NRCW: step Gram
-- statement:
--   The NRCW construction uses the step Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/StepGram.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/StepGram.lean#L16-L34

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_f7.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_StepGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.PairValDefs Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.NRCW.stepGram (D : D7) : StepGram D := by sorry
