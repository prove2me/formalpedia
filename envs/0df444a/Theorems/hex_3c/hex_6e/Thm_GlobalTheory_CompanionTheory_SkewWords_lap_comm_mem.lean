-- Prove2me | Theorems.hex_3c.hex_6e.Thm_GlobalTheory_CompanionTheory_SkewWords_lap_comm_mem
-- name    : GlobalTheory.CompanionTheory.SkewWords.lap_comm_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:20:28.615625+00:00
-- url     : https://prove2.me/theorems/3c6eb8f4-4cce-5c65-bb0f-00090388d201
-- title:
--   Skew Words: lap comm mem
-- statement:
--   The Skew Words construction uses the lap comm mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L106-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L106-L116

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

theorem GlobalTheory.CompanionTheory.SkewWords.lap_comm_mem (c : ι → ι → ι → ℝ) (hc : ∀ i j, X i * X j - X j * X i = ∑ k, (c i j k : ℂ) • X k)
    (w : List ι) : lap X * wd X w - wd X w * lap X ∈ wspan X (w.length + 1) := by sorry
