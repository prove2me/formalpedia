-- Prove2me | Theorems.hex_2e.hex_a3.Thm_GlobalTheory_CompanionTheory_WaveMult_conj_coshT_cas
-- name    : GlobalTheory.CompanionTheory.WaveMult.conj_coshT_cas
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:07:40.733975+00:00
-- url     : https://prove2.me/theorems/2ea3e5a9-2127-5743-a075-fe99d91d1cda
-- title:
--   Wave Mult: conj cosh T cas
-- statement:
--   The Wave Mult construction uses the conj cosh T cas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoshTransformCasimirReal.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoshTransformCasimirReal.lean#L103-L111

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondGelfandInvariantValueEq
import Definitions.hex_eb.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoshTransformCasimirReal
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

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
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult

theorem GlobalTheory.CompanionTheory.WaveMult.conj_coshT_cas : ∀ (n : ℕ) (χ : Inf n) (g : ℝ → ℝ) (T : ℝ), IsHerm χ → IsBump g T →
    conj (coshT g (cas χ)) = coshT g (cas χ) := by sorry
