-- Prove2me | solution 1 for hasFDerivAt_planeWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:51:52.385666+00:00
-- url     : https://prove2.me/submissions/1dba35f7-2b16-4ac8-ae29-5056bc9fd7d1

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (ξ z : ℂ) :
    HasFDerivAt (planeWave ξ) (planeWave ξ z • pwL ξ) z :=
  (pwL ξ).hasFDerivAt.cexp
