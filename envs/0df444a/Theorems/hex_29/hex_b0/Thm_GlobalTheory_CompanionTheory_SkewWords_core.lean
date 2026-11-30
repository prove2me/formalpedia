-- Prove2me | Theorems.hex_29.hex_b0.Thm_GlobalTheory_CompanionTheory_SkewWords_core
-- name    : GlobalTheory.CompanionTheory.SkewWords.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:20:24.292364+00:00
-- url     : https://prove2.me/theorems/29b0db0f-1fa6-52ae-bb73-4f6e51d1cdcf
-- title:
--   Skew Words: core
-- statement:
--   The Skew Words construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L147-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L147-L163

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

theorem GlobalTheory.CompanionTheory.SkewWords.core (hs : ∀ i u v, ⟪X i u, v⟫_ℂ = -⟪u, X i v⟫_ℂ) (i b : ι) (w : List ι) (u : V) :
    ‖wd X (i :: b :: w) u‖ ^ 2 ≤ ‖wd X (b :: b :: w) u‖ * ‖wd X w (lap X u)‖ +
      ‖wd X (b :: w) u‖ * ‖(lap X * wd X (b :: w) - wd X (b :: w) * lap X) u‖ := by sorry
