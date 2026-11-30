-- Prove2me | Theorems.hex_14.hex_4b.Thm_PI_TermsAtPtFiniteW_HeisW_hae
-- name    : PI.TermsAtPtFiniteW.HeisW.hae
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:58:28.067915+00:00
-- url     : https://prove2.me/theorems/144be5eb-370a-5e01-a348-71c19a8ebdeb
-- title:
--   Heis W: hae
-- statement:
--   The Heis W construction uses the hae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/HeisOpHolds.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/HeisOpHolds.lean#L41-L42

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_bd.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_HeisOpHolds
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
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.HeisW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (e a : Fin r → S.V) (s : Matrix (Fin r) (Fin r) E)
  (hiso : ∀ c d, S.hT (e c) (e d) = 0) (hea : ∀ c d, S.hT (e c) (a d) = 0)
include hiso hea
omit hiso

theorem PI.TermsAtPtFiniteW.HeisW.hae (c d : Fin r) : S.hT (a c) (e d) = 0 := by sorry
