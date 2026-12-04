-- Prove2me | Theorems.hex_1b.hex_c8.Thm_GlobalTheory_CompanionTheory_GrSplitField_nonempty_grSplit
-- name    : GlobalTheory.CompanionTheory.GrSplitField.nonempty_grSplit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:03:27.880497+00:00
-- url     : https://prove2.me/theorems/1bc85a26-62ea-54e1-bb81-3f03b6f687a0
-- title:
--   Gr Split Field: nonempty gr Split
-- statement:
--   The Gr Split Field construction uses the nonempty gr Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedSplittingOverField.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedSplittingOverField.lean#L31-L43

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_86.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverField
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrSplitField

theorem GlobalTheory.CompanionTheory.GrSplitField.nonempty_grSplit : ∀ {K B : Type} [Field K] [CommRing B] [Algebra K B] {I : Ideal B} (γ : DividedPowers I) (m : ℕ),
    pdP γ m = ⊥ → Nonempty (GrSplit K γ m) := by sorry
