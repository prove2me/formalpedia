-- Prove2me | Theorems.hex_0b.hex_a8.Thm_PI_FRS_xv_apply
-- name    : PI.FRS.xv_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:35:55.042088+00:00
-- url     : https://prove2.me/theorems/0ba88e95-d7cf-56fe-b59a-27c7c22a1865
-- title:
--   FRS: xv apply
-- statement:
--   The FRS construction uses the xv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/XvMemLieN.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/XvMemLieN.lean#L13-L13

import Mathlib
import Definitions.hex_8b.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CNeZeroOfSame
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_f1.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_XvMemLieN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem PI.FRS.xv_apply (x v y : S.V) : xv S x v y = S.hT v y • x - S.hT x y • v := by sorry
