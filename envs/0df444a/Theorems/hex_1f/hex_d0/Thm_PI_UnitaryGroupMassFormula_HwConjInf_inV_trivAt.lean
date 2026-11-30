-- Prove2me | Theorems.hex_1f.hex_d0.Thm_PI_UnitaryGroupMassFormula_HwConjInf_inV_trivAt
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.inV_trivAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:58:05.038169+00:00
-- url     : https://prove2.me/theorems/1fd0d327-41f7-5f9e-987b-69183033aa8f
-- title:
--   Hw Conj Inf: in V triv At
-- statement:
--   The Hw Conj Inf construction uses the in V triv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/VmulCommEvPt.lean#L70-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/VmulCommEvPt.lean#L70-L83

import Definitions.hex_4c.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ConjugationSwap
import Definitions.hex_f9.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_VmulCommEvPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem PI.UnitaryGroupMassFormula.HwConjInf.inV_trivAt (τ : L →+* ℂ) (y : Vars L n → ℂ) (hy : InV y) : InV (trivAt τ y) := by sorry
