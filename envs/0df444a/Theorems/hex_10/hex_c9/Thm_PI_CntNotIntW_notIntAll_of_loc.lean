-- Prove2me | Theorems.hex_10.hex_c9.Thm_PI_CntNotIntW_notIntAll_of_loc
-- name    : PI.CntNotIntW.notIntAll_of_loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:42:31.224436+00:00
-- url     : https://prove2.me/theorems/10c9a05f-e257-53a8-b2bc-a87af11eb702
-- title:
--   Cnt Not Int W: not Int All of loc
-- statement:
--   The Cnt Not Int W construction uses the not Int All of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NotIntAllOfLoc.lean#L144-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NotIntAllOfLoc.lean#L144-L145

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

theorem PI.CntNotIntW.notIntAll_of_loc (hL : LocGen) (hN : NormG) : PI.CntLocalParts.NotIntAll := by sorry
