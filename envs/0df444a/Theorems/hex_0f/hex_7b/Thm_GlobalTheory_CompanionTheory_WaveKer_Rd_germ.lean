-- Prove2me | Theorems.hex_0f.hex_7b.Thm_GlobalTheory_CompanionTheory_WaveKer_Rd_germ
-- name    : GlobalTheory.CompanionTheory.WaveKer.Rd_germ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:39:48.247247+00:00
-- url     : https://prove2.me/theorems/0f7b8e43-5f49-43cb-b208-be0ec4c9c847
-- title:
--   Wave Ker: Rd germ
-- statement:
--   The Wave Ker construction uses the Rd germ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelExistence.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelExistence.lean#L20-L28

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_06.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveKer
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveKer.Rd_germ (X : Mat n) {f : Mat n → V} {x : Mat n} (h : f =ᶠ[𝓝 x] 0) :
    Rd X f =ᶠ[𝓝 x] 0 := by sorry
