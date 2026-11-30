-- Prove2me | solution 1 for ConstGapCircuits.CG.opNorm_mono_psd
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:34:54.572907+00:00
-- url     : https://prove2.me/submissions/ab5f1eb4-2c85-4687-b07d-4c911ad19c32

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder
open ConstGapCircuits

open scoped Matrix.Norms.L2Operator MatrixOrder in
theorem solution {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ)
    (hX : X.PosSemidef) (hXY : (Y - X).PosSemidef) : opNorm X ≤ opNorm Y := by
  have h0 : (0 : Matrix (Fin d) (Fin d) ℂ) ≤ X := hX.nonneg
  have h1 : X ≤ Y := Matrix.le_iff.mpr hXY
  have := CStarAlgebra.norm_le_norm_of_nonneg_of_le h0 h1
  unfold opNorm
  rw [← Matrix.cstar_norm_def, ← Matrix.cstar_norm_def]
  exact this
