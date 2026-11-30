-- Prove2me | Theorems.hex_18.hex_0f.Thm_PI_UnitaryGroupMassFormula_HwConjInf_longest_element_mem
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.longest_element_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:58:47.908927+00:00
-- url     : https://prove2.me/theorems/180f5358-48c0-42d7-bdcb-50f95d9cb3ae
-- title:
--   Hw Conj Inf: longest element mem
-- statement:
--   The Hw Conj Inf construction uses the longest element mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/LongestElementTranspose.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/LongestElementTranspose.lean#L43-L45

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

theorem PI.UnitaryGroupMassFormula.HwConjInf.longest_element_mem : (w0L : GL (Fin n) L) ∈ GQ0 L n := by sorry
