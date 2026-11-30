-- Prove2me | Theorems.hex_36.hex_1a.Thm_GlobalTheory_CompanionTheory_GelC_trace_conj
-- name    : GlobalTheory.CompanionTheory.GelC.trace_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:59:43.836198+00:00
-- url     : https://prove2.me/theorems/361a7161-6aa1-57cb-ae90-f47c8cb00efe
-- title:
--   Gel C: trace conj
-- statement:
--   The Gel C construction uses the trace conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean#L64-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean#L64-L110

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
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CompanionTheory.GelC.trace_conj (e : Matrix (Fin n) (Fin n) A) (r : A) (N M : Matrix (Fin n) (Fin n) ℂ) (hNM : N * M = 1) (hMN : M * N = 1)
    (h : ∀ p b, ∑ a, N p a • (e a b * r) = ∑ d, N d b • (r * e p d)) (m : ℕ) :
    r * (e ^ m).trace = (e ^ m).trace * r := by sorry
