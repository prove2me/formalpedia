-- Prove2me | Theorems.hex_3a.hex_21.Thm_GlobalTheory_CompanionTheory_CoefId_score_tZero_level
-- name    : GlobalTheory.CompanionTheory.CoefId.score_tZero_level
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:39.66202+00:00
-- url     : https://prove2.me/theorems/3a21f53f-8caa-5183-b579-6f40a2926abb
-- title:
--   Coef Id: score t Zero level
-- statement:
--   The Coef Id construction uses the score t Zero level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreTZeroEqLevelCount.lean#L8-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreTZeroEqLevelCount.lean#L8-L69

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_2b.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreTZeroEqLevelCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId

theorem GlobalTheory.CompanionTheory.CoefId.score_tZero_level : ∀ {n : ℕ} (lev : Fin n → ℕ), Monotone lev → ∀ a : Fin n,
    score (tZero lev) a = ((univ.filter fun b => lev a < lev b).card : ℤ)
      - ((univ.filter fun b => lev b < lev a).card : ℤ) + ((a : ℕ) : ℤ) := by sorry
