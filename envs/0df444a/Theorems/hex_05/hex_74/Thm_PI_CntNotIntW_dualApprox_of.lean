-- Prove2me | Theorems.hex_05.hex_74.Thm_PI_CntNotIntW_dualApprox_of
-- name    : PI.CntNotIntW.dualApprox_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:43:00.503503+00:00
-- url     : https://prove2.me/theorems/0574c663-9cd6-5c3b-b41b-ac3bf9f41702
-- title:
--   Cnt Not Int W: dual Approx of
-- statement:
--   The Cnt Not Int W construction uses the dual Approx of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/DApprox.lean#L180-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/DApprox.lean#L180-L185

import Mathlib
import Definitions.hex_74.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
import Definitions.hex_17.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TraceOfKer
import Definitions.hex_7c.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DSurjDef
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S
open Classical ValuativeRel
open scoped TensorProduct

theorem PI.CntNotIntW.dualApprox_of (hS : PowSmall) (hP : PiSurj) : DualApprox := by sorry
