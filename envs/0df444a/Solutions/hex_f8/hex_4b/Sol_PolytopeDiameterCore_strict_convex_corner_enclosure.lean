-- Prove2me | solution 1 for PolytopeDiameterCore.strict_convex_corner_enclosure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:02:57.064598+00:00
-- url     : https://prove2.me/submissions/c0e905c5-0d89-48e5-b55e-ea1c2fb5618a

import Definitions.hex_c5.hex_57.Def_PolytopeDiameterCore_82FRE5

open PolytopeDiameterCore

theorem solution (a c u v : Int) (hac : a < c) (hu : 0 < u) (hv : 0 < v) :
    (u + v) * a < u * a + v * c ∧ u * a + v * c < (u + v) * c := by
  have h1 : 0 < v * (c - a) := Int.mul_pos hv (by omega)
  have h2 : 0 < u * (c - a) := Int.mul_pos hu (by omega)
  rw [Int.mul_sub] at h1 h2
  rw [Int.add_mul, Int.add_mul]
  constructor <;> omega
