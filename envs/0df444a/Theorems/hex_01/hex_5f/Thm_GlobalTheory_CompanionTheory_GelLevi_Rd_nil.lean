-- Prove2me | Theorems.hex_01.hex_5f.Thm_GlobalTheory_CompanionTheory_GelLevi_Rd_nil
-- name    : GlobalTheory.CompanionTheory.GelLevi.Rd_nil
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:59:58.818143+00:00
-- url     : https://prove2.me/theorems/015f15c0-9bf2-5413-bc2b-dbe7b9e3f92a
-- title:
--   Gel Levi: Rd nil
-- statement:
--   The Gel Levi construction uses the Rd nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L302-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L302-L329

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

theorem GlobalTheory.CompanionTheory.GelLevi.Rd_nil (blk : Fin n → ℕ) {x : Mat n → V} (hx : ContDiffOn ℝ ∞ x (GLs n))
    (hinv : ∀ u : Mat n, (∀ a b, ¬ blk a < blk b → (u - 1) a b = 0) → ∀ g ∈ GLs n, x (u * g) = x g)
    {g : Mat n} (hg : g ∈ GLs n) (hb : ∀ a b, blk a ≠ blk b → g a b = 0) {X : Mat n}
    (hX : ∀ a b, ¬ blk a < blk b → X a b = 0) : Rd X x g = 0 := by sorry
