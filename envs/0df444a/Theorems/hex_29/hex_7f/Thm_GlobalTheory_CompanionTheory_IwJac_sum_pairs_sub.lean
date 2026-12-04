-- Prove2me | Theorems.hex_29.hex_7f.Thm_GlobalTheory_CompanionTheory_IwJac_sum_pairs_sub
-- name    : GlobalTheory.CompanionTheory.IwJac.sum_pairs_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:22:14.527483+00:00
-- url     : https://prove2.me/theorems/297f4559-ad57-59ad-88ab-ac63d625d06a
-- title:
--   Iw Jac: sum pairs sub
-- statement:
--   The Iw Jac construction uses the sum pairs sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumDiagPairsToNatEqWeightedSum.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumDiagPairsToNatEqWeightedSum.lean#L11-L34

import Mathlib
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_f8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumDiagPairsToNatEqWeightedSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac

theorem GlobalTheory.CompanionTheory.IwJac.sum_pairs_sub (n : ℕ) (x : Fin n → ℤ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (x p.1 - x p.2) =
      ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℕ)) * x i := by sorry
