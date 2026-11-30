-- Prove2me | Theorems.hex_32.hex_58.Thm_GlobalTheory_CompanionTheory_Count_one_dim_partial
-- name    : GlobalTheory.CompanionTheory.Count.one_dim_partial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T11:34:12.572385+00:00
-- url     : https://prove2.me/theorems/32582af2-51b0-4f2f-ad29-a162599de89d
-- title:
--   Count: one dim partial
-- statement:
--   The Count construction uses the one dim partial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSumDecayBound.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSumDecayBound.lean#L18-L31

import Mathlib
import Definitions.hex_78.hex_64.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiDimensional
import Definitions.hex_78.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSumDecayBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Count

theorem GlobalTheory.CompanionTheory.Count.one_dim_partial (b : ℝ) (hb : 0 < b) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 + ((k : ℝ) + 1) / b) ^ 2)⁻¹ ≤ b - b ^ 2 / (b + N) := by sorry
