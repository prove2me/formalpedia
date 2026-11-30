-- Prove2me | solution 1 for fderiv_fbWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:37:42.60924+00:00
-- url     : https://prove2.me/submissions/e8e9fc90-629d-42e1-bff0-f4dfb3076b40

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_3a.hex_fb.Thm_circCoeff_herglotzDir_fourier
public import Theorems.hex_5b.hex_bb.Thm_circPos_apply
public import Theorems.hex_cd.hex_92.Thm_fderiv_herglotzWave_apply


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (n : ℤ) (z w : ℂ) :
    fderiv ℝ (fbWave k n) z w =
      -(I * k / 2) * (w * fbWave k (n - 1) z + conj w * fbWave k (n + 1) z) := by
  rw [fbWave, fderiv_herglotzWave_apply, herglotzVec, circPos_apply,
    circCoeff_herglotzDir_fourier, circCoeff_herglotzDir_fourier]
  simp
