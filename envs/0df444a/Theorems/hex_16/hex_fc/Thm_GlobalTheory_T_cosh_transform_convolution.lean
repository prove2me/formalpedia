-- Prove2me | Theorems.hex_16.hex_fc.Thm_GlobalTheory_T_cosh_transform_convolution
-- name    : GlobalTheory.T.cosh_transform_convolution
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:21:20.455404+00:00
-- url     : https://prove2.me/theorems/16fc516b-6117-5616-8b1b-15d902503ee2
-- title:
--   T: cosh transform convolution
-- statement:
--   The T construction uses the cosh transform convolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoshTransformConvolutionStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoshTransformConvolutionStatement.lean#L12-L13

import Mathlib
import Definitions.hex_23.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoshTransformConvolution
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d8.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoshTransformConvolutionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cosh_transform_convolution : ∀ (g g' : ℝ → ℝ) (T T' : ℝ) (c : ℂ), IsBump g T → IsBump g' T' → coshT g c * coshT g' c = coshT (gconv g g') c := by sorry
