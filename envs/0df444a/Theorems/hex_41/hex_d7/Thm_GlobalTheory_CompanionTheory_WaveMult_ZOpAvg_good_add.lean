-- Prove2me | Theorems.hex_41.hex_d7.Thm_GlobalTheory_CompanionTheory_WaveMult_ZOpAvg_good_add
-- name    : GlobalTheory.CompanionTheory.WaveMult.ZOpAvg.good_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:26:12.615733+00:00
-- url     : https://prove2.me/theorems/41d7d36a-af67-4ba2-9810-9d9ae8d6f130
-- title:
--   ZOp Avg: good add
-- statement:
--   The ZOp Avg construction uses the good add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CenterOperatorCommutesIntegral.lean#L159-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CenterOperatorCommutesIntegral.lean#L159-L167

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_4a.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorCommutesIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace Topology
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.ZOpAvg
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveMult.ZOpAvg.good_add {L₁ L₂ : (Mat n → V) → (Mat n → V)} (h₁ : Good L₁) (h₂ : Good L₂) :
    Good (fun f => L₁ f + L₂ f) := by sorry
