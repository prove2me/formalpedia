-- Prove2me | Theorems.hex_1f.hex_78.Thm_GlobalTheory_CompanionTheory_TensEigSecond_core
-- name    : GlobalTheory.CompanionTheory.TensEigSecond.core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:32:09.813442+00:00
-- url     : https://prove2.me/theorems/1f78d3fb-aa1f-561d-8c16-71a64b74bf8b
-- title:
--   Tens Eig Second: core
-- statement:
--   The Tens Eig Second construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEigenReal.lean#L63-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEigenReal.lean#L63-L137

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_32.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEigenReal
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensEigSecond
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.TensEigSecond.core {Y : Type} (A : Module.End ℂ V) (B : Y → Module.End ℂ W) (a : ℂ) (ha : a ≠ 0) (mu : Y → ℂ)
    (hmu : ∀ y, mu y ≠ 0) (v : V ⊗[ℂ] W) (hv : v ≠ 0)
    (h : ∀ y, TensorProduct.map A (B y) v = (a * mu y) • v) :
    ∃ (l : Module.Dual ℂ V) (c : ℂ), c ≠ 0 ∧ contr v l ≠ 0 ∧
      ∀ y, B y (contr v l) = (c * mu y) • contr v l := by sorry
