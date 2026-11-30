-- Prove2me | solution 1 for formB_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:51.751062+00:00
-- url     : https://prove2.me/submissions/ba211091-b055-428e-b84c-8efcd8681fc0

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_3c.hex_c0.Thm_green_duality_L2

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {p q : ℂ → ℝ} (hp : MemLp p 2 (volume.restrict (ball (0 : ℂ) 1))) (hpm : StronglyMeasurable p)
    (hq : MemLp q 2 (volume.restrict (ball (0 : ℂ) 1))) (hqm : StronglyMeasurable q) : formB p q = formB q p :=
  green_duality_L2 hq hqm hp hpm
