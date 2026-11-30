-- Prove2me | solution 1 for hasCompactSupport_clm_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:11.090003+00:00
-- url     : https://prove2.me/submissions/daa838a3-d78c-4e13-8027-215feac56dd8

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {L : ℂ → ℂ →L[ℝ] ℂ} (h : HasCompactSupport L) (v : ℂ) :
    HasCompactSupport fun x => L x v :=
  h.comp_left (g := fun T : ℂ →L[ℝ] ℂ => T v) (by simp)
