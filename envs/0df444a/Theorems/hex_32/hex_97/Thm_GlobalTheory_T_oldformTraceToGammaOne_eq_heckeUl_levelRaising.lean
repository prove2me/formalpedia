-- Prove2me | Theorems.hex_32.hex_97.Thm_GlobalTheory_T_oldformTraceToGammaOne_eq_heckeUl_levelRaising
-- name    : GlobalTheory.T.oldformTraceToGammaOne_eq_heckeUl_levelRaising
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:18:03.014378+00:00
-- url     : https://prove2.me/theorems/32978034-8212-5f54-b0ff-19f2b264b105
-- title:
--   T: oldform Trace To Gamma One eq hecke Ul level Raising
-- statement:
--   The T construction uses the oldform Trace To Gamma One eq hecke Ul level Raising property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OldformTraceToGammaOneEqHeckeUlLevelRaisingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OldformTraceToGammaOneEqHeckeUlLevelRaisingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OldformTraceToGammaOneEqHeckeUlLevelRaising
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_66.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OldformTraceToGammaOneEqHeckeUlLevelRaisingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.oldformTraceToGammaOne_eq_heckeUl_levelRaising : ∀ (N l : ℕ) (k : ℤ) (a b : ℤ) (h : (l : ℤ) * b - N * a = 1) (G : ℍ → ℂ), 0 < l → trOld k N l a b h G = G + ((l : ℂ) ^ (2 - k)) • UlF k l (G ∣[k] toGL (wOld N l a b)) := by sorry
