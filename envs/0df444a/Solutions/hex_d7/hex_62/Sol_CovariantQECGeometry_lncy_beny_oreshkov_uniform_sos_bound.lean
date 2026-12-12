-- Prove2me | solution 1 for CovariantQECGeometry.lncy_beny_oreshkov_uniform_sos_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:56:47.859334+00:00
-- url     : https://prove2.me/submissions/cacd7a79-9599-466e-ac7d-e6ffa5255243

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
import Theorems.hex_30.hex_de.Thm_CovariantQECGeometry_int_mul_self_nonneg

open CovariantQECGeometry

theorem solution (g d p q : Int) (hg : 0 < g) (hgd : g < d) :
    let C := 4 * (d - g) ^ 2 + g ^ 2
    0 < C
    ∧ C ^ 2 * p ^ 2 - 4 * C * g * d * p * q + 4 * g ^ 2 * d ^ 2 * q ^ 2 = (C * p - 2 * g * d * q) ^ 2
    ∧ 0 ≤ (C * p - 2 * g * d * q) ^ 2 := by
  have h1 : 0 < (d - g) * (d - g) := Int.mul_pos (by omega) (by omega)
  have h2 : 0 < g * g := Int.mul_pos hg hg
  have hsq := int_mul_self_nonneg ((4 * (d - g) ^ 2 + g ^ 2) * p - 2 * g * d * q)
  refine ⟨by grind, by grind, by grind⟩
