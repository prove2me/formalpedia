-- Prove2me | Theorems.hex_15.hex_44.Thm_GlobalTheory_CompanionTheory_GelLevi_Rd_left
-- name    : GlobalTheory.CompanionTheory.GelLevi.Rd_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:59:57.341688+00:00
-- url     : https://prove2.me/theorems/15447f33-3239-56da-b56a-0c1e98a6ce23
-- title:
--   Gel Levi: Rd left
-- statement:
--   The Gel Levi construction uses the Rd left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L290-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L290-L300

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

theorem GlobalTheory.CompanionTheory.GelLevi.Rd_left {x : Mat n → V} (hx : ContDiffOn ℝ ∞ x (GLs n)) {u : Mat n} (hu : u ∈ GLs n)
    (hinv : ∀ g ∈ GLs n, x (u * g) = x g) (X : Mat n) {g : Mat n} (hg : g ∈ GLs n) :
    Rd X x (u * g) = Rd X x g := by sorry
