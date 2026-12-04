-- Prove2me | Theorems.hex_0d.hex_e7.Thm_GlobalTheory_CompanionTheory_AvgFree_Cov_sum_near
-- name    : GlobalTheory.CompanionTheory.AvgFree.Cov.sum_near
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:08:23.893813+00:00
-- url     : https://prove2.me/theorems/0de7142d-afb0-5d9e-be95-1e46cc0cf1cd
-- title:
--   Cov: sum near
-- statement:
--   The Cov construction uses the sum near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLatticeCharacterIntegral.lean#L116-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLatticeCharacterIntegral.lean#L116-L143

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_94.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_Imports
import Definitions.hex_db.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeCharacterIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.Cov

theorem GlobalTheory.CompanionTheory.AvgFree.Cov.sum_near {K : Type} [CommRing K] (O : Subring K) (L : Submodule O K) (s : K) {n M : ℕ}
    (X : Fin n → Fin M → K) (hX : ∀ i k, X i k ∈ L) (l : Fin n) (a a0 : Fin n → K) (hl : a l = a0 l)
    (h : ∀ i, i ≠ l → ∃ o ∈ O, a i - a0 i = s * o) (k : Fin M)
    (h0 : ∑ i, X i k * a0 i ∈ (fun x => s * x) '' (L : Set K)) :
    ∑ i, X i k * a i ∈ (fun x => s * x) '' (L : Set K) := by sorry
