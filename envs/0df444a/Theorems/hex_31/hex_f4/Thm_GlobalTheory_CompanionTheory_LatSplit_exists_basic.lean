-- Prove2me | Theorems.hex_31.hex_f4.Thm_GlobalTheory_CompanionTheory_LatSplit_exists_basic
-- name    : GlobalTheory.CompanionTheory.LatSplit.exists_basic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:36:40.516824+00:00
-- url     : https://prove2.me/theorems/31f4afc4-5245-5cb9-9c9b-a643af4e9028
-- title:
--   Lat Split: exists basic
-- statement:
--   The Lat Split construction uses the exists basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedSplittingOverLatticeBase.lean#L211-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedSplittingOverLatticeBase.lean#L211-L235

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverLatticeBase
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatSplit
variable {O N : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup N] [Module O N]

theorem GlobalTheory.CompanionTheory.LatSplit.exists_basic (ht : ∀ (a : O) (n : N), a ≠ 0 → a • n = 0 → n = 0) (c : O) (hc : c ≠ 0) :
    ∃ P : Submodule O N, Module.Free O P ∧ (∀ n, ∃ p ∈ P, ∃ z, n = p + c • z) ∧
      ∀ n, c • n ∈ P → n ∈ P := by sorry
