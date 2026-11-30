-- Prove2me | Theorems.hex_13.hex_d0.Thm_CompanionTheory_Zuck_trivial_rep_admissible
-- name    : CompanionTheory.Zuck.trivial_rep_admissible
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:15:22.131428+00:00
-- url     : https://prove2.me/theorems/13d09e14-3f1e-5cc6-ab86-e3755a849059
-- title:
--   Zuck: trivial rep admissible
-- statement:
--   The Zuck construction uses the trivial rep admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/DecompositionOfInjective.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/DecompositionOfInjective.lean#L59-L62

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem CompanionTheory.Zuck.trivial_rep_admissible : OKTriv := by sorry
