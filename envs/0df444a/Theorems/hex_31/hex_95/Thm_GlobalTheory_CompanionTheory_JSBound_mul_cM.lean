-- Prove2me | Theorems.hex_31.hex_95.Thm_GlobalTheory_CompanionTheory_JSBound_mul_cM
-- name    : GlobalTheory.CompanionTheory.JSBound.mul_cM
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:51:57.659901+00:00
-- url     : https://prove2.me/theorems/31952dd2-e981-593f-bca4-558a6f6381a0
-- title:
--   JSBound: mul c M
-- statement:
--   The JSBound construction uses the mul c M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L169-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L169-L194

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] {n : ℕ}

theorem GlobalTheory.CompanionTheory.JSBound.mul_cM {k : ℕ} (hk : k + 1 ≤ n) (g : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i j : Fin n, k + 1 ≤ (i : ℕ) → g i j = (1 : Matrix (Fin n) (Fin n) F) i j)
    (x : Fin (k + 1) → F) :
    g * cM n k x = cM n k ((g.submatrix (Fin.castLE hk) (Fin.castLE hk)) *ᵥ x) := by sorry
