-- Prove2me | Theorems.hex_0b.hex_fc.Thm_GlobalTheory_CompanionTheory_GelC_right_derivative_commutator
-- name    : GlobalTheory.CompanionTheory.GelC.right_derivative_commutator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:04:54.072193+00:00
-- url     : https://prove2.me/theorems/0bfcdb09-403a-564b-b109-43c2aa7fa06e
-- title:
--   Gel C: right derivative commutator
-- statement:
--   The Gel C construction uses the right derivative commutator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean#L279-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean#L279-L293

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

theorem GlobalTheory.CompanionTheory.GelC.right_derivative_commutator (Z W : Mat n) :
    (rd Z * rd (Complex.I • W) - rd (Complex.I • W) * rd Z : Module.End ℂ (Sm n V)) = rd (Complex.I • (Z * W - W * Z)) ∧
    (rd (Complex.I • Z) * rd W - rd W * rd (Complex.I • Z) : Module.End ℂ (Sm n V)) = rd (Complex.I • (Z * W - W * Z)) ∧
    (rd (Complex.I • Z) * rd (Complex.I • W) - rd (Complex.I • W) * rd (Complex.I • Z) : Module.End ℂ (Sm n V)) =
      -rd (Z * W - W * Z) := by sorry
