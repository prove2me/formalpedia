-- Prove2me | Theorems.hex_3f.hex_5a.Thm_GlobalTheory_CompanionTheory_WordProd_Intl_succ_mem_range_consEmb
-- name    : GlobalTheory.CompanionTheory.WordProd.Intl.succ_mem_range_consEmb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:10:08.128729+00:00
-- url     : https://prove2.me/theorems/3f5ab23e-54e0-5012-95a0-cdb96fa358e5
-- title:
--   Intl: succ mem range cons Emb
-- statement:
--   The Intl construction uses the succ mem range cons Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterleavingTwoColourEmbedding.lean#L43-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterleavingTwoColourEmbedding.lean#L43-L55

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

theorem GlobalTheory.CompanionTheory.WordProd.Intl.succ_mem_range_consEmb {m k : ℕ} (σ : Fin m ↪o Fin k) (j : Fin k) :
    j.succ ∈ Set.range (consEmb σ) ↔ j ∈ Set.range σ := by sorry
