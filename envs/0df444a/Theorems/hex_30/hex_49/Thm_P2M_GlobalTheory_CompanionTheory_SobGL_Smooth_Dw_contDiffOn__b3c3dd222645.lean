-- Prove2me | Theorems.hex_30.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_Dw_contDiffOn__b3c3dd222645
-- name    : P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_Dw_contDiffOn__b3c3dd222645
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:11:53.168379+00:00
-- url     : https://prove2.me/theorems/30498be8-6d20-5a55-97ee-539c7da7e160
-- title:
--   P2 M Global Theory Companion Theory Sob GL Smooth Dw cont Diff On  b3c3dd222645: P2 M Global Theory Companion Theory Sob GL Smooth Dw cont Diff On  b3c3dd222645
-- statement:
--   The P2 M Global Theory Companion Theory Sob GL Smooth Dw cont Diff On  b3c3dd222645 construction uses the P2 M Global Theory Companion Theory Sob GL Smooth Dw cont Diff On  b3c3dd222645 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartAndRightWordsSmooth.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartAndRightWordsSmooth.lean#L42-L48

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.Smooth

theorem P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_Dw_contDiffOn__b3c3dd222645 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) (L : List (Idx n)) :
    ContDiffOn ℝ ∞ (Dw L f) (GLs n) := by sorry

alias «GlobalTheory».«CompanionTheory».«SobGL».«Smooth».«Dw_contDiffOn'» := P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_Dw_contDiffOn__b3c3dd222645
