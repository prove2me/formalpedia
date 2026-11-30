-- Prove2me | Theorems.hex_35.hex_58.Thm_GlobalTheory_CompanionTheory_CovRoot_exists_retraction
-- name    : GlobalTheory.CompanionTheory.CovRoot.exists_retraction
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:57:27.132133+00:00
-- url     : https://prove2.me/theorems/35584882-9db3-52b0-8c76-b2c5b938b14e
-- title:
--   Cov Root: exists retraction
-- statement:
--   The Cov Root construction uses the exists retraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRetraction.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRetraction.lean#L13-L21

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_9c.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneTmulMemRangeIff
import Definitions.hex_32.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovOfAlgHom
import Definitions.hex_e0.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPQ
import Definitions.hex_96.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusPowerSolutionLiftStatement
import Definitions.hex_fe.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectFrobeniusRootSolutionStatement
import Definitions.hex_f6.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRetraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CovRoot

theorem GlobalTheory.CompanionTheory.CovRoot.exists_retraction {A : Type} [CommRing A] (P : Polynomial A) (hP : P.Monic)
    (hd : 0 < P.natDegree) : ∃ ρ : AdjoinRoot P →ₗ[A] A, ρ 1 = 1 := by sorry
