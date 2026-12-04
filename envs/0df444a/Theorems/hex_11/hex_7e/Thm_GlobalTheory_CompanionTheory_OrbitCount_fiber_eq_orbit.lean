-- Prove2me | Theorems.hex_11.hex_7e.Thm_GlobalTheory_CompanionTheory_OrbitCount_fiber_eq_orbit
-- name    : GlobalTheory.CompanionTheory.OrbitCount.fiber_eq_orbit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:55:57.541676+00:00
-- url     : https://prove2.me/theorems/117ed690-2dad-5162-ada6-aecb5f68270c
-- title:
--   Orbit Count: fiber eq orbit
-- statement:
--   The Orbit Count construction uses the fiber eq orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L256-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L256-L302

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
variable {Z L : Subgroup H} {Δ M : Subgroup (H × H)}

theorem GlobalTheory.CompanionTheory.OrbitCount.fiber_eq_orbit (hΔ : ∀ g, g ∈ Δ ↔ g.1 = g.2 ∧ g.1 ∈ Z)
    (hM : ∀ g, g ∈ M ↔ g.1 ∈ L ∧ g.2 ∈ L) (x h : H) :
    {p : H ⧸ L | DoubleCoset.mk Δ M (x, p.out) = DoubleCoset.mk Δ M (x, h)} =
      MulAction.orbit (Z ⊓ cj L x : Subgroup H) (QuotientGroup.mk h : H ⧸ L) := by sorry
