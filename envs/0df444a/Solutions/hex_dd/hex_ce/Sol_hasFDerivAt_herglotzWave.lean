-- Prove2me | solution 1 for hasFDerivAt_herglotzWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:36:12.818523+00:00
-- url     : https://prove2.me/submissions/ddc321c0-24f5-42b0-b9c5-226dd4e55685

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_07.hex_d5.Thm_hasFDerivAt_herglotzDir

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution (k : ℝ) (a : CircFun) (z : ℂ) :
    HasFDerivAt (herglotzWave k a)
      (((circCoeff 0).restrictScalars ℝ) ∘L
        (ContinuousLinearMap.mul ℝ CircFun (herglotzDir k a z)) ∘L herglotzPhase k) z :=
  ((circCoeff 0).restrictScalars ℝ).hasFDerivAt.comp z (hasFDerivAt_herglotzDir k a z)
