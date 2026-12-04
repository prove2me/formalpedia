-- Prove2me | Theorems.hex_00.hex_9a.Thm_GlobalTheory_CompanionTheory_BZInd_isSmoothChar_invHalf
-- name    : GlobalTheory.CompanionTheory.BZInd.isSmoothChar_invHalf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:48.278991+00:00
-- url     : https://prove2.me/theorems/009a647b-cade-5133-beab-f97956b64151
-- title:
--   BZInd: is Smooth Char inv Half
-- statement:
--   The BZInd construction uses the is Smooth Char inv Half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ParabolicInductionFiniteLength.lean#L67-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ParabolicInductionFiniteLength.lean#L67-L79

import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Mathlib

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZInd
open GroundTheory.Automorphic.Parabolic (levi levi_le_blockUpper mem_levi sqrtModular invSqrtModular leviIncl
  parabolicInd parabolicIndSpace)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r : ℕ} {d : Fin r → ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.BZInd.isSmoothChar_invHalf : IsSmoothChar (invHalf k d) := by sorry
