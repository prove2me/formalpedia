-- Prove2me | solution 1 for fourier_add_pt
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T17:58:00.310949+00:00
-- url     : https://prove2.me/submissions/72ebd534-6cfc-4fbc-987d-d9c8ca3e6521

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem solution {T : ℝ} (n : ℤ) (x y : AddCircle T) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp [fourier_apply, smul_add, AddCircle.toCircle_add]
