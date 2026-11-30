-- Prove2me | Theorems.hex_39.hex_79.Thm_PI_UnitaryGroupMassFormula_CntFormula_defFinW_of
-- name    : PI.UnitaryGroupMassFormula.CntFormula.defFinW_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:57:58.488674+00:00
-- url     : https://prove2.me/theorems/397922f4-e27b-53df-aec3-4af9f9ef5c32
-- title:
--   Cnt Formula: def Fin W of
-- statement:
--   The Cnt Formula construction uses the def Fin W of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DefFinWOf.lean#L24-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DefFinWOf.lean#L24-L95

import Mathlib
import Definitions.hex_36.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_Development
import Definitions.hex_8e.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FiniteLeOfPosDef
import Definitions.hex_78.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DefFinWOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.defFinW_of (hW : WPos) : DefFinW := by sorry
