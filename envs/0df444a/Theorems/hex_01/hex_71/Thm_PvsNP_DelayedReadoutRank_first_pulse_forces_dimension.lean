-- Prove2me | Theorems.hex_01.hex_71.Thm_PvsNP_DelayedReadoutRank_first_pulse_forces_dimension
-- name    : PvsNP.DelayedReadoutRank.first_pulse_forces_dimension
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T13:58:46.41448+00:00
-- url     : https://prove2.me/theorems/0171c9b7-ee5b-52ab-b16e-285734ce666f
-- title:
--   A delayed first nonzero scalar observation forces the state dimension
-- statement:
--   Let a finite-dimensional linear dynamical system start at a fixed vector and have a linear scalar readout. If the readout is zero at every time strictly before T and is nonzero at T, prove that the dimension is at least T+1. Readouts beyond T may be arbitrary.
-- source:
--   Hankel rank in minimal linear realizations, applied to the first nonzero output on one fixed trajectory.

import Mathlib

set_option autoImplicit false

theorem PvsNP.DelayedReadoutRank.first_pulse_forces_dimension {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (op : Module.End K V)
    (read : V →ₗ[K] K) (seed : V) (delay : ℕ)
    (quiet : ∀ t < delay, read ((op^t) seed) = 0)
    (pulse : read ((op^delay) seed) ≠ 0) :
    delay+1 ≤ Module.finrank K V := by
  sorry
