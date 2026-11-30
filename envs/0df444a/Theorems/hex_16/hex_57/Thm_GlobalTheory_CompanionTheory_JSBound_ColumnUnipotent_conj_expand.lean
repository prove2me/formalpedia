-- Prove2me | Theorems.hex_16.hex_57.Thm_GlobalTheory_CompanionTheory_JSBound_ColumnUnipotent_conj_expand
-- name    : GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent.conj_expand
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:52:00.445752+00:00
-- url     : https://prove2.me/theorems/165716b7-f0e4-50e2-8bd7-6a05b8d36301
-- title:
--   Column Unipotent: conj expand
-- statement:
--   The Column Unipotent construction uses the conj expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CMEqZeroOfNe.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CMEqZeroOfNe.lean#L72-L75

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fa.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CMEqZeroOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent
variable {F : Type} [Field F] {n : ℕ}

theorem GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent.conj_expand {M C : Matrix (Fin n) (Fin n) F} (hMC : M * C = C) (hCC : C * C = 0) :
    (1 + C) * M * (1 - C) = M + C * M - C := by sorry
