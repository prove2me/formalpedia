-- Prove2me | Theorems.hex_24.hex_09.Thm_GlobalTheory_CompanionTheory_SubEmb_subEmbedding
-- name    : GlobalTheory.CompanionTheory.SubEmb.subEmbedding
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:35:30.493978+00:00
-- url     : https://prove2.me/theorems/240999d3-3093-5bed-ab59-ca032b232190
-- title:
--   Sub Emb: sub Embedding
-- statement:
--   The Sub Emb construction uses the sub Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportSubschemeEmbedding.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportSubschemeEmbedding.lean#L8-L9

import Mathlib
import Definitions.hex_91.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInjectiveOfSubsingleton
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_88.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportSubschemeEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.Exponents
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SubEmb

theorem GlobalTheory.CompanionTheory.SubEmb.subEmbedding : Ysupp.SubEmbedding := by sorry
