-- Prove2me | Theorems.hex_24.hex_3a.Thm_PI_FRS_hT_Xa_of
-- name    : PI.FRS.hT_Xa_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:24:15.017726+00:00
-- url     : https://prove2.me/theorems/243ab18e-09d7-5afe-a25e-3f2916332d10
-- title:
--   FRS: h T Xa of
-- statement:
--   The FRS construction uses the h T Xa of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CNeZeroOfSame.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CNeZeroOfSame.lean#L32-L37

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_8b.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CNeZeroOfSame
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

theorem PI.FRS.hT_Xa_of (F : FlagG S r T) (v : S.V) (a : ℕ)
    (hv : ∀ j : Fin r, j.val < a → S.hT v (F.e j) = 0) : ∀ y ∈ F.Xa a, S.hT v y = 0 := by sorry
