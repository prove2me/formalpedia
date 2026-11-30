-- Prove2me | Theorems.hex_07.hex_40.Thm_CompanionTheory_Zuck_decomposition_of_injective
-- name    : CompanionTheory.Zuck.decomposition_of_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:15:45.291397+00:00
-- url     : https://prove2.me/theorems/0740501c-e029-55c8-8bca-7250731a0477
-- title:
--   Zuck: decomposition of injective
-- statement:
--   The Zuck construction uses the decomposition of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/DecompositionOfInjective.lean#L14-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/DecompositionOfInjective.lean#L14-L55

import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_51.hex_4f.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_IsFRepDualStandardUnitaryRep
import Definitions.hex_b2.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_HpkMulMulHpkApply
import Definitions.hex_e3.hex_df.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_DecompositionOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData

theorem CompanionTheory.Zuck.decomposition_of_injective : DecOfInj := by sorry
