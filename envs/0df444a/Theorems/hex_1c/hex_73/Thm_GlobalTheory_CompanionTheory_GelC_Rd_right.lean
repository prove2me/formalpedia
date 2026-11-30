-- Prove2me | Theorems.hex_1c.hex_73.Thm_GlobalTheory_CompanionTheory_GelC_Rd_right
-- name    : GlobalTheory.CompanionTheory.GelC.Rd_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:59:33.11749+00:00
-- url     : https://prove2.me/theorems/1c73f0ab-0ff7-55a1-90fa-a96802258dee
-- title:
--   Gel C: Rd right
-- statement:
--   The Gel C construction uses the Rd right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean#L409-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean#L409-L420

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelC
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.RCalc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']

theorem GlobalTheory.CompanionTheory.GelC.Rd_right (X h : Mat n) (hh : h ∈ GLs n) {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) {g : Mat n}
    (hg : g ∈ GLs n) : Rd X (fun y => f (y * h)) g = Rd (h⁻¹ * X * h) f (g * h) := by sorry
