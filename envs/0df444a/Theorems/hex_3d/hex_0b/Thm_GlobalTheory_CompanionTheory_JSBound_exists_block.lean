-- Prove2me | Theorems.hex_3d.hex_0b.Thm_GlobalTheory_CompanionTheory_JSBound_exists_block
-- name    : GlobalTheory.CompanionTheory.JSBound.exists_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:51:57.785149+00:00
-- url     : https://prove2.me/theorems/3d0bdda9-7dc2-59b1-9cf5-38a08b4a4a0c
-- title:
--   JSBound: exists block
-- statement:
--   The JSBound construction uses the exists block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L250-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L250-L264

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

theorem GlobalTheory.CompanionTheory.JSBound.exists_block {k : ℕ} (hk : k + 1 < n) (g : GL (Fin n) F) (hg : inP (k + 1) g) :
    ∃ t : GL (Fin (k + 1)) F, (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F) =
        (g : Matrix (Fin n) (Fin n) F).submatrix (Fin.castLE hk.le) (Fin.castLE hk.le) ∧
      (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F).det = (g : Matrix (Fin n) (Fin n) F).det := by sorry
