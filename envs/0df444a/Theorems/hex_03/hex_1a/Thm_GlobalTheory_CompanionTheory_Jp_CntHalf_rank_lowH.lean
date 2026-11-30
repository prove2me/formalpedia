-- Prove2me | Theorems.hex_03.hex_1a.Thm_GlobalTheory_CompanionTheory_Jp_CntHalf_rank_lowH
-- name    : GlobalTheory.CompanionTheory.Jp.CntHalf.rank_lowH
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:53:44.385958+00:00
-- url     : https://prove2.me/theorems/031ad673-c2ad-50e5-b5bb-f08b0fdc4a85
-- title:
--   Cnt Half: rank low H
-- statement:
--   The Cnt Half construction uses the rank low H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardFixedLowerRightBlock.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardFixedLowerRightBlock.lean#L21-L24

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e6.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardFixedLowerRightBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.CntHalf
variable {k : Type} [Field k] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.CntHalf.rank_lowH (g : GL (Ix n) k) : (lowH g).rank = n := by sorry
