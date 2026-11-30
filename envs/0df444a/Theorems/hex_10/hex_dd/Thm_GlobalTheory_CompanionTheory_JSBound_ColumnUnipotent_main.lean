-- Prove2me | Theorems.hex_10.hex_dd.Thm_GlobalTheory_CompanionTheory_JSBound_ColumnUnipotent_main
-- name    : GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:00.676386+00:00
-- url     : https://prove2.me/theorems/10ddc59e-3b37-5f15-8aed-a3bc6854d69f
-- title:
--   Column Unipotent: main
-- statement:
--   The Column Unipotent construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CMEqZeroOfNe.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CMEqZeroOfNe.lean#L143-L145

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

theorem GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent.main : ColumnsUnipotent := by sorry
