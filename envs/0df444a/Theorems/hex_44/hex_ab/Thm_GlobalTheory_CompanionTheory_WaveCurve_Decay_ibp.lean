-- Prove2me | Theorems.hex_44.hex_ab.Thm_GlobalTheory_CompanionTheory_WaveCurve_Decay_ibp
-- name    : GlobalTheory.CompanionTheory.WaveCurve.Decay.ibp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:28:50.529479+00:00
-- url     : https://prove2.me/theorems/44abda05-70d4-5457-8929-1795767386d3
-- title:
--   Decay: ibp
-- statement:
--   The Decay construction uses the ibp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PaleyWienerDecay.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PaleyWienerDecay.lean#L43-L51

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
import Definitions.hex_ae.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PaleyWienerDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ZeroAtInfty ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve GlobalTheory.CompanionTheory.WaveCurve.Decay
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.WaveCurve
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))

theorem GlobalTheory.CompanionTheory.WaveCurve.Decay.ibp {φ : ℝ → ℝ} (h : Tst φ) (j : ℕ) (y : ℝ) :
    ∫ t, (φ t : ℂ) * chj (j + 1) t y = - ∫ t, ((deriv φ t : ℝ) : ℂ) * chj j t y := by sorry
