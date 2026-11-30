-- Prove2me | Theorems.hex_08.hex_c6.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_gram_pair
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.gram_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:54:51.235363+00:00
-- url     : https://prove2.me/theorems/08c633df-3633-5ff9-91a3-59acc6bacf9b
-- title:
--   R6: gram pair
-- statement:
--   The R6 construction uses the gram pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/LinearIndependentOfDetGram.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/LinearIndependentOfDetGram.lean#L51-L60

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_39.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LinearIndependentOfDetGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.Cnt
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.gram_pair {T T' : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
    (Z : MatZ D) (hZ : ZhatL (lf D F0) F' = Z) :
    gram (VS D).hT (Sum.elim F0.fvec F'.fl.fvec) = Ga T T' Z := by sorry
