-- Prove2me | Theorems.hex_1c.hex_f4.Thm_GlobalTheory_CompanionTheory_WordProd_Intl_shiftEmb_apply
-- name    : GlobalTheory.CompanionTheory.WordProd.Intl.shiftEmb_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:09:33.993759+00:00
-- url     : https://prove2.me/theorems/1cf433ed-5c6d-536f-8958-863ff4e29bdb
-- title:
--   Intl: shift Emb apply
-- statement:
--   The Intl construction uses the shift Emb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterleavingTwoColourEmbedding.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterleavingTwoColourEmbedding.lean#L37-L38

import Mathlib
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClOfSelf
import Definitions.hex_ac.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterleavingTwoColourEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M GlobalTheory.CompanionTheory.WordProd
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordProd GlobalTheory.CompanionTheory.WordProd.Intl

theorem GlobalTheory.CompanionTheory.WordProd.Intl.shiftEmb_apply {m k : ℕ} (σ : Fin m ↪o Fin k) (a : Fin m) :
    shiftEmb σ a = (σ a).succ := by sorry

attribute [defeq] GlobalTheory.CompanionTheory.WordProd.Intl.shiftEmb_apply
