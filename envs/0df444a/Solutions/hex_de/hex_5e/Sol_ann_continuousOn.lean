-- Prove2me | solution 1 for ann_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:29.37196+00:00
-- url     : https://prove2.me/submissions/23c572fe-b006-498e-b62c-3882a392ca43

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (annulus a b)) :
    ContinuousOn ψ (annulus a b) := hψ.1.continuousOn
