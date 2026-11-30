-- Prove2me | Theorems.hex_41.hex_dd.Thm_PI_FRS_coefX_of_mem
-- name    : PI.FRS.coefX_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:34:41.488559+00:00
-- url     : https://prove2.me/theorems/41ddd052-0d03-4085-9e29-12782a08ac23
-- title:
--   FRS: coef X of mem
-- statement:
--   The FRS construction uses the coef X of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean#L14-L17

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_38.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CoefXOfMem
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem PI.FRS.coefX_of_mem (F : FlagG S r T) (x : S.V) (hx : x ∈ Submodule.span E (Set.range F.e))
    (k : Fin r) : F.coefX x k = F.e_indep.repr ⟨x, hx⟩ k := by sorry
