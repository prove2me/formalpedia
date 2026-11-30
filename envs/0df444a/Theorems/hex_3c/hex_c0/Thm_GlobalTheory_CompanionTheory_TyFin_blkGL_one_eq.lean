-- Prove2me | Theorems.hex_3c.hex_c0.Thm_GlobalTheory_CompanionTheory_TyFin_blkGL_one_eq
-- name    : GlobalTheory.CompanionTheory.TyFin.blkGL_one_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T19:32:56.849059+00:00
-- url     : https://prove2.me/theorems/3cc081ec-4b96-4b2a-bec3-605656a847ab
-- title:
--   Ty Fin: blk GL one eq
-- statement:
--   The Ty Fin construction uses the blk GL one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraDimension.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraDimension.lean#L9-L17

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_c4.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarishChandraCharacterStatement
import Definitions.hex_46.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarishChandraDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin

theorem GlobalTheory.CompanionTheory.TyFin.blkGL_one_eq {K : Type} [Field K] [Fintype K] [DecidableEq K] {ι : Type} [Fintype ι]
    [DecidableEq ι] {s : ℕ} (b : ι → Fin s) (c : Fin s) :
    blkGL b c (1 : GL ι K) = 1 := by sorry
