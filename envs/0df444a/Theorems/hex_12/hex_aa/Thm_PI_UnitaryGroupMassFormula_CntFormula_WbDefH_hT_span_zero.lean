-- Prove2me | Theorems.hex_12.hex_aa.Thm_PI_UnitaryGroupMassFormula_CntFormula_WbDefH_hT_span_zero
-- name    : PI.UnitaryGroupMassFormula.CntFormula.WbDefH.hT_span_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:55:29.449165+00:00
-- url     : https://prove2.me/theorems/12aa45b4-b245-532a-bdf7-f707dc64ed11
-- title:
--   Wb Def H: h T span zero
-- statement:
--   The Wb Def H construction uses the h T span zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CardLeOfNonpos.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CardLeOfNonpos.lean#L31-L40

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_ea.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CTEqConjTranspose
import Definitions.hex_dc.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CardLeOfNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Module Formalism.BasicNotions
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.WbDefH
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem PI.UnitaryGroupMassFormula.CntFormula.WbDefH.hT_span_zero (S : HSpace E) {ι : Type} (f : ι → S.V) (y : S.V) (h : ∀ i, S.hT (f i) y = 0) :
    ∀ x ∈ Submodule.span E (Set.range f), S.hT x y = 0 := by sorry
