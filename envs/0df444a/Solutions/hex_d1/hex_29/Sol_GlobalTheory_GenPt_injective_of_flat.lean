-- Prove2me | solution 1 for GlobalTheory.GenPt.injective_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:26:40.233769+00:00
-- url     : https://prove2.me/submissions/bf9bbcbf-0a52-41d6-a06a-9ac3a53cdb8e

import Mathlib
theorem solution {A R : Type} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R]
    (φ : A →+* R) (hφ : φ.Flat) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  letI := φ.toAlgebra
  haveI : Module.Flat A R := hφ
  by_contra h
  have hreg : a ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero h
  have := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R) hreg
  have h1 : a • (1:R) = a • (0:R) := by
    rw [smul_zero, Algebra.smul_def, RingHom.algebraMap_toAlgebra, ha, zero_mul]
  exact one_ne_zero (this h1)
