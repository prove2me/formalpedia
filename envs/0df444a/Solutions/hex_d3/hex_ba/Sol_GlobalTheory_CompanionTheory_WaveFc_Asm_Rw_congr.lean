-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveFc.Asm.Rw_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:22:23.368246+00:00
-- url     : https://prove2.me/submissions/2298cc4c-91dc-4f4b-9513-46405bde55c9

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
import Theorems.hex_15.hex_a4.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_Rd_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveFc GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveFc.Asm
theorem _root_.solution (w : List (Bool × Fin n × Fin n)) {f f' : Mat n → V} (h : ∀ y ∈ GLs n, f y = f' y) :
    ∀ g ∈ GLs n, Rw w f g = Rw w f' g := by
  induction w with
  | nil => exact h
  | cons p w ih => exact Rd_congr _ ih
end GlobalTheory.CompanionTheory.WaveFc.Asm
