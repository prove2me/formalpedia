-- Prove2me | Theorems.hex_0c.hex_3f.Thm_PI_TermsAtPtFiniteW_CellW_not_nat_lt_cast
-- name    : PI.TermsAtPtFiniteW.CellW.not_nat_lt_cast
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:27:39.328138+00:00
-- url     : https://prove2.me/theorems/0c3f11ac-fec9-5298-a95b-43957c13b8c1
-- title:
--   Cell W: not nat lt cast
-- statement:
--   The Cell W construction uses the not nat lt cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/CellBlock.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/CellBlock.lean#L115-L116

import Mathlib
import Definitions.hex_c8.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase
import Definitions.hex_0a.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBlock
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
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.CellW
open NumberField Formalism.MainNotions.S Matrix
variable {E : Type} [Field E] [NumberField E]
variable {K : Type*} {s n : ℕ}
variable [CommRing K]

theorem PI.TermsAtPtFiniteW.CellW.not_nat_lt_cast (i : Fin n) (j : Fin s) : ¬ Fin.natAdd s i < Fin.castAdd n j := by sorry
