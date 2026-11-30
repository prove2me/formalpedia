-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GelLevi.nil_mem_GLs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T17:07:09.316551+00:00
-- url     : https://prove2.me/submissions/1b915989-ca86-48df-b972-d4701f191e31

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

theorem solution (blk : Fin n → ℕ) {u : Mat n} (hu : ∀ a b, ¬ blk a < blk b → (u - 1) a b = 0) : u ∈ GLs n := by
  have hbt : u.BlockTriangular blk := by
    intro i j hij
    have h := hu i j (not_lt.mpr hij.le)
    have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
    simpa [Matrix.sub_apply, Matrix.one_apply, hne] using h
  have hdet : u.det = 1 := by
    rw [hbt.det]
    apply Finset.prod_eq_one
    intro k _
    have : u.toSquareBlock blk k = 1 := by
      ext i j
      have h := hu i j (by rw [i.2, j.2]; exact lt_irrefl _)
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply]
      rw [Matrix.sub_apply, sub_eq_zero] at h
      rw [h, Matrix.one_apply]
      simp [Subtype.ext_iff]
    rw [this, Matrix.det_one]
  show u.det ≠ 0
  rw [hdet]; exact one_ne_zero

