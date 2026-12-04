-- Prove2me | Theorems.hex_40.hex_81.Thm_GlobalTheory_CompanionTheory_OrbitCount_wt_invariant
-- name    : GlobalTheory.CompanionTheory.OrbitCount.wt_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:56:45.517092+00:00
-- url     : https://prove2.me/theorems/40812404-b5bd-5300-ae8d-ca187bf725ef
-- title:
--   Orbit Count: wt invariant
-- statement:
--   The Orbit Count construction uses the wt invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L171-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L171-L187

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

theorem GlobalTheory.CompanionTheory.OrbitCount.wt_invariant {Z L C : Subgroup H} (hC : ∀ t ∈ Z, ∀ c ∈ C, t * c * t⁻¹ ∈ C)
    {t l l' : H} (ht : t ∈ Z) (hl : l ∈ L) (hl' : l' ∈ L) (x h : H) :
    wt Z L C (t * x * l, t * h * l') = wt Z L C (x, h) := by sorry
