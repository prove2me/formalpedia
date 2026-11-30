-- Prove2me | Theorems.hex_25.hex_2f.Thm_GlobalTheory_CompanionTheory_SkewWords_bsum_le_card
-- name    : GlobalTheory.CompanionTheory.SkewWords.bsum_le_card
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:23:26.063697+00:00
-- url     : https://prove2.me/theorems/252fc4d6-f267-5bb1-938b-08e308e01f79
-- title:
--   Skew Words: bsum le card
-- statement:
--   The Skew Words construction uses the bsum le card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L187-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L187-L191

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_6f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraEstimateForRegularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SkewWords
variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype ι]
  (X : ι → Module.End ℂ V)

theorem GlobalTheory.CompanionTheory.SkewWords.bsum_le_card (m : ℕ) (u : V) (D : ℝ) (h : ∀ v : List.Vector ι m, ‖wd X v.1 u‖ ≤ D) :
    bsum X m u ≤ (Fintype.card (List.Vector ι m) : ℝ) * D := by sorry
