-- Prove2me | Theorems.hex_19.hex_6b.Thm_GlobalTheory_CompanionTheory_GelLevi_Rd_levi
-- name    : GlobalTheory.CompanionTheory.GelLevi.Rd_levi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:59:58.85055+00:00
-- url     : https://prove2.me/theorems/196b2c7b-a364-5711-a556-a41c8ced932a
-- title:
--   Gel Levi: Rd levi
-- statement:
--   The Gel Levi construction uses the Rd levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L331-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L331-L349

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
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
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.GelLevi.Rd_levi (blk : Fin n → ℕ) {x : Mat n → V} (hx : ContDiffOn ℝ ∞ x (GLs n))
    (hz : ∀ g ∈ GLs n, (∀ a b, blk a ≠ blk b → g a b = 0) → x g = 0)
    {g : Mat n} (hg : g ∈ GLs n) (hb : ∀ a b, blk a ≠ blk b → g a b = 0) {X : Mat n}
    (hX : ∀ a b, blk a ≠ blk b → X a b = 0) : Rd X x g = 0 := by sorry
