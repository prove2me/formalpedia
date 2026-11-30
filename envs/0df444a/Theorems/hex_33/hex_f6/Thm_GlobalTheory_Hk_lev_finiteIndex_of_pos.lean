-- Prove2me | Theorems.hex_33.hex_f6.Thm_GlobalTheory_Hk_lev_finiteIndex_of_pos
-- name    : GlobalTheory.Hk.lev_finiteIndex_of_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:04:52.917132+00:00
-- url     : https://prove2.me/theorems/33f66bf8-dc97-53ba-bbbf-2959fd9bf797
-- title:
--   Hk: lev finite Index of pos
-- statement:
--   The Hk construction uses the lev finite Index of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashRatIsBoundedAtGamma1InterGamma0Level.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashRatIsBoundedAtGamma1InterGamma0Level.lean#L7-L11

import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_6f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashRatIsBoundedAtGamma1InterGamma0Level
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.lev_finiteIndex_of_pos (N l : ℕ) (hN : 0 < N) (hl : 0 < l) : (lev N l).FiniteIndex := by sorry
