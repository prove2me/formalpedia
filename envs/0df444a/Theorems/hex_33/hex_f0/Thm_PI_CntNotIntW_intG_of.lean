-- Prove2me | Theorems.hex_33.hex_f0.Thm_PI_CntNotIntW_intG_of
-- name    : PI.CntNotIntW.intG_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:42:19.679912+00:00
-- url     : https://prove2.me/theorems/33f03702-f48e-50b1-90d7-09329115d0c0
-- title:
--   Cnt Not Int W: int G of
-- statement:
--   The Cnt Not Int W construction uses the int G of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NotIntAllOfLoc.lean#L139-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NotIntAllOfLoc.lean#L139-L142

import Mathlib
import Definitions.hex_34.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseMulEquiv
import Definitions.hex_04.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NotIntAllOfLoc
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
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.CntNotIntW.intG_of (hN : NormG) : IntG := by sorry
