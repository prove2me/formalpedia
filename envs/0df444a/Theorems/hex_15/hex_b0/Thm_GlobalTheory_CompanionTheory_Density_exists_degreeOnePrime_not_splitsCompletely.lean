-- Prove2me | Theorems.hex_15.hex_b0.Thm_GlobalTheory_CompanionTheory_Density_exists_degreeOnePrime_not_splitsCompletely
-- name    : GlobalTheory.CompanionTheory.Density.exists_degreeOnePrime_not_splitsCompletely
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:04:11.260007+00:00
-- url     : https://prove2.me/theorems/15b020c0-1e8c-4e18-a779-39921fb91881
-- title:
--   Density: exists degree One Prime not splits Completely
-- statement:
--   The Density construction uses the exists degree One Prime not splits Completely property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDegreeOnePrimeNotSplitsCompletely.lean#L9-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDegreeOnePrimeNotSplitsCompletely.lean#L9-L43

import Mathlib
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_27.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDegreeOnePrimeNotSplitsCompletely
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Density
open Filter Topology Set

theorem GlobalTheory.CompanionTheory.Density.exists_degreeOnePrime_not_splitsCompletely :
    ∀ (L F M : Type) [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] [Field M]
      [NumberField M] [Algebra F M] [IsGalois F M], 1 < Module.finrank F M →
      ∀ B : Set (HeightOneSpectrum (𝓞 F)), B.Finite →
        ∃ v ∈ degreeOnePrimes L F, v ∉ B ∧ ¬ SplitsCompletely M v := by sorry
