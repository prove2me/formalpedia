-- Prove2me | Theorems.hex_05.hex_e6.Thm_GlobalTheory_CompanionTheory_WaveCurve_hyp_le
-- name    : GlobalTheory.CompanionTheory.WaveCurve.hyp_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:29:09.238301+00:00
-- url     : https://prove2.me/theorems/05e67531-e1f9-4e00-b9cc-fc94623ad51c
-- title:
--   Wave Curve: hyp le
-- statement:
--   The Wave Curve construction uses the hyp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L100-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L100-L108

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics
open scoped ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve
open PositivityTheory.RgBcC.Fc
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))

theorem GlobalTheory.CompanionTheory.WaveCurve.hyp_le (j : ℕ) (t y : ℝ) :
    ‖(if Even j then Complex.cosh else Complex.sinh) ((t : ℂ) * sg(y))‖ ≤
      Real.exp (|t| * Real.sqrt (max y 0)) := by sorry
