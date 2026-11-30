-- Prove2me | solution 1 for fderiv_fderiv_planeWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:55:33.054467+00:00
-- url     : https://prove2.me/submissions/716a6cbb-b5aa-4830-8eb7-843c8a00e722

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_d4.hex_71.Thm_hasFDerivAt_planeWave

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (ξ z v w : ℂ) :
    fderiv ℝ (fderiv ℝ (planeWave ξ)) z v w = planeWave ξ z * pwL ξ v * pwL ξ w := by
  have h1 : fderiv ℝ (planeWave ξ) = fun y => planeWave ξ y • pwL ξ := by
    funext y; exact (hasFDerivAt_planeWave ξ y).fderiv
  rw [h1, ((hasFDerivAt_planeWave ξ z).smul_const (pwL ξ)).fderiv]
  simp [smul_eq_mul, mul_assoc]
