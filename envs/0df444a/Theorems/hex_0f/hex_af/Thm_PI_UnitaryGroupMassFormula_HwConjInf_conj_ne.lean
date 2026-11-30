-- Prove2me | Theorems.hex_0f.hex_af.Thm_PI_UnitaryGroupMassFormula_HwConjInf_conj_ne
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.conj_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:13:22.961579+00:00
-- url     : https://prove2.me/theorems/0faf1135-decd-5c46-8200-fa71e8c408f0
-- title:
--   Hw Conj Inf: conj ne
-- statement:
--   The Hw Conj Inf construction uses the conj ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/LongestElementTranspose.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/LongestElementTranspose.lean#L16-L19

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
import Definitions.hex_29.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_LongestElementTranspose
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

theorem PI.UnitaryGroupMassFormula.HwConjInf.conj_ne (τ : L →+* ℂ) : ComplexEmbedding.conjugate τ ≠ τ := by sorry
