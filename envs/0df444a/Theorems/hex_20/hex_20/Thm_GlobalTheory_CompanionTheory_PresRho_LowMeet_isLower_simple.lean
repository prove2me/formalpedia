-- Prove2me | Theorems.hex_20.hex_20.Thm_GlobalTheory_CompanionTheory_PresRho_LowMeet_isLower_simple
-- name    : GlobalTheory.CompanionTheory.PresRho.LowMeet.isLower_simple
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:06:26.905498+00:00
-- url     : https://prove2.me/theorems/20208407-b137-5f28-aeb4-c55da565e5dd
-- title:
--   Low Meet: is Lower simple
-- statement:
--   The Low Meet construction uses the is Lower simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowSpanInfIdealLeSquareSpan.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowSpanInfIdealLeSquareSpan.lean#L53-L54

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_27.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowSpanInfIdealLeSquareSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho GlobalTheory.CompanionTheory.PresRho.LowMeet
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresRho.LowMeet.isLower_simple {i j : Fin n} (hij : (j : ℕ) = i + 1) : IsLower (j, i) := by sorry
