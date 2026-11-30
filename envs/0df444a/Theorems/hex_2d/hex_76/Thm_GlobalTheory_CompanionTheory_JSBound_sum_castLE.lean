-- Prove2me | Theorems.hex_2d.hex_76.Thm_GlobalTheory_CompanionTheory_JSBound_sum_castLE
-- name    : GlobalTheory.CompanionTheory.JSBound.sum_castLE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:51:58.361047+00:00
-- url     : https://prove2.me/theorems/2d7646a8-5fd7-51f9-9982-3abcaed91b44
-- title:
--   JSBound: sum cast LE
-- statement:
--   The JSBound construction uses the sum cast LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L154-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L154-L167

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

theorem GlobalTheory.CompanionTheory.JSBound.sum_castLE {k : ℕ} (hk : k + 1 ≤ n) (f : Fin n → F)
    (hf : ∀ l : Fin n, ¬(l : ℕ) < k + 1 → f l = 0) :
    ∑ l, f l = ∑ l : Fin (k + 1), f (Fin.castLE hk l) := by sorry
