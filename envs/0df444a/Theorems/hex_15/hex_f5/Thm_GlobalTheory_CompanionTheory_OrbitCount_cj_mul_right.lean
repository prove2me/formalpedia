-- Prove2me | Theorems.hex_15.hex_f5.Thm_GlobalTheory_CompanionTheory_OrbitCount_cj_mul_right
-- name    : GlobalTheory.CompanionTheory.OrbitCount.cj_mul_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:55:29.258946+00:00
-- url     : https://prove2.me/theorems/15f554f3-f083-5f86-bb44-58fb07af5a62
-- title:
--   Orbit Count: cj mul right
-- statement:
--   The Orbit Count construction uses the cj mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L138-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L138-L149

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]

theorem GlobalTheory.CompanionTheory.OrbitCount.cj_mul_right {L : Subgroup H} {l : H} (hl : l ∈ L) (x : H) : cj L (x * l) = cj L x := by sorry
