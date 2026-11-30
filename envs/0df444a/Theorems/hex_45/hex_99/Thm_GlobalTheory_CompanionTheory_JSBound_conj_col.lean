-- Prove2me | Theorems.hex_45.hex_99.Thm_GlobalTheory_CompanionTheory_JSBound_conj_col
-- name    : GlobalTheory.CompanionTheory.JSBound.conj_col
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:51:57.636064+00:00
-- url     : https://prove2.me/theorems/45992d7a-31c3-5eb7-9b01-8655086fe5df
-- title:
--   JSBound: conj col
-- statement:
--   The JSBound construction uses the conj col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L212-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L212-L221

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

theorem GlobalTheory.CompanionTheory.JSBound.conj_col {k : ℕ} (hk : k + 1 < n) (g : GL (Fin n) F)
    (hM : ∀ i j : Fin n, k + 1 ≤ (i : ℕ) →
      (g : Matrix (Fin n) (Fin n) F) i j = (1 : Matrix (Fin n) (Fin n) F) i j)
    (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F)
    (ht : t = (g : Matrix (Fin n) (Fin n) F).submatrix (Fin.castLE hk.le) (Fin.castLE hk.le))
    (x : Fin (k + 1) → F) : g * col n k x = col n k (t *ᵥ x) * g := by sorry
