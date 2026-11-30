-- Prove2me | Theorems.hex_0e.hex_c3.Thm_GlobalTheory_CompanionTheory_TowerLen_isFiniteLength_level
-- name    : GlobalTheory.CompanionTheory.TowerLen.isFiniteLength_level
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:04.64443+00:00
-- url     : https://prove2.me/theorems/0ec35af9-761e-5b03-b8b0-5c662e49b3e9
-- title:
--   Tower Len: is Finite Length level
-- statement:
--   The Tower Len construction uses the is Finite Length level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLengthOfLseqFirst.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLengthOfLseqFirst.lean#L27-L42

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_91.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthOfLseqFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerLen

theorem GlobalTheory.CompanionTheory.TowerLen.isFiniteLength_level : ∀ (W : Type) [CommRing W] (l : ℕ) (S S' : Sys.{1} W) (_ : LSeq l S S'),
    IsFiniteLength W (S.M 1) → ∀ n, IsFiniteLength W (S.M n) := by sorry
