-- Prove2me | Theorems.hex_25.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_BasisBase_dividedPowerFiltration_anti__e3772404298f
-- name    : P2M_GlobalTheory_CompanionTheory_BasisBase_dividedPowerFiltration_anti__e3772404298f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:46.278919+00:00
-- url     : https://prove2.me/theorems/25e7ffdf-15de-5bb1-9aae-cdc07bc8f3ec
-- title:
--   P2 M Global Theory Companion Theory Basis Base divided Power Filtration anti  e3772404298f: P2 M Global Theory Companion Theory Basis Base divided Power Filtration anti  e3772404298f
-- statement:
--   The P2 M Global Theory Companion Theory Basis Base divided Power Filtration anti  e3772404298f construction uses the P2 M Global Theory Companion Theory Basis Base divided Power Filtration anti  e3772404298f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BasisBOfBcOn.lean#L125-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BasisBOfBcOn.lean#L125-L127

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijectiveStatement
import Definitions.hex_d6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltrationStatement
import Definitions.hex_75.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverFieldStatement
import Definitions.hex_b9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZKApply
import Definitions.hex_06.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPullBasisFiltrationStatement
import Definitions.hex_71.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientFiltrationBijectiveOfCoverStatement
import Definitions.hex_54.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasisBOfBcOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasisBase
universe w w'

theorem P2M_GlobalTheory_CompanionTheory_BasisBase_dividedPowerFiltration_anti__e3772404298f {B : Type} [CommRing B] {I : Ideal B} (γ : DividedPowers I) {a b : ℕ} (h : a ≤ b) :
    pdP γ b ≤ pdP γ a := by sorry

alias «GlobalTheory».«CompanionTheory».«BasisBase».«dividedPowerFiltration_anti'» := P2M_GlobalTheory_CompanionTheory_BasisBase_dividedPowerFiltration_anti__e3772404298f
