-- Prove2me | solution 1 for P2M_fderiv_herglotzWave_apply__25bdd0304b57
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:29:36.419881+00:00
-- url     : https://prove2.me/submissions/2b98d4f9-24ff-4ab1-9784-cc9f0472d571

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_dd.hex_ce.Thm_hasFDerivAt_herglotzWave


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (a : CircFun) (y w : ℂ) :
    fderiv ℝ (herglotzWave k a) y w = circCoeff 0 (herglotzDir k a y * herglotzPhase k w) := by
  rw [(hasFDerivAt_herglotzWave k a y).fderiv]
  rfl
