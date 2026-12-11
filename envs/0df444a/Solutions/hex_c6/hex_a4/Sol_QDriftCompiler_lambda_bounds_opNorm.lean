-- Prove2me | solution 1 for QDriftCompiler.lambda_bounds_opNorm
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-11T03:00:03.00946+00:00
-- url     : https://prove2.me/submissions/763aaadb-ac79-4921-a0e0-afe728b27034

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal
open QDriftCompiler QAlgorithms

noncomputable section

theorem solution {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) :
    opNorm (hamiltonian h Hs) ≤ lam h := by
  letI : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℂ) := Matrix.instL2OpNormedAddCommGroup
  letI : NormedSpace ℂ (Matrix (Fin d) (Fin d) ℂ) := Matrix.instL2OpNormedSpace
  unfold opNorm hamiltonian lam at *
  calc ‖∑ j, (h j : ℂ) • Hs j‖
      ≤ ∑ j, ‖(h j : ℂ) • Hs j‖ := norm_sum_le _ _
    _ = ∑ j, h j * ‖Hs j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hh j).le]
    _ ≤ ∑ j, h j * 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (hnorm j) (hh j).le
    _ = ∑ j, h j := by simp
