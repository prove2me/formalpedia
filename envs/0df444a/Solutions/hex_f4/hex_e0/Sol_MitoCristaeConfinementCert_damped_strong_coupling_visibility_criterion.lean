-- Prove2me | solution 1 for MitoCristaeConfinementCert.damped_strong_coupling_visibility_criterion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:41:07.641899+00:00
-- url     : https://prove2.me/submissions/c67d1a41-0618-48be-ae4b-b59b7b0649ee

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem solution (g gc gm : Int)
    (hg : 0 < g) (hgc : 0 <= gc) (hgm : 0 <= gm)
    (hVis : gc + gm < 4 * g) :
    (gc - gm) * (gc - gm) < 16 * (g * g) /\
    2528 < 2594 /\
    2594 < 5056 /\
    17 * 143 < 2528 := by
  have h1 : (gc - gm) * (gc - gm) <= (gc + gm) * (gc + gm) := by
    have hDiff : (gc + gm) * (gc + gm) - (gc - gm) * (gc - gm) = 4 * (gc * gm) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm gm gc]
      omega
    have hnn : 0 <= 4 * (gc * gm) := Int.mul_nonneg (by omega) (Int.mul_nonneg hgc hgm)
    omega
  have h2 : (gc + gm) * (gc + gm) < (4 * g) * (4 * g) := by
    have hA : (gc + gm) * (gc + gm) <= (gc + gm) * (4 * g) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hB : (gc + gm) * (4 * g) < (4 * g) * (4 * g) :=
      Int.mul_lt_mul_of_pos_right hVis (by omega)
    omega
  have h16 : (4 * g) * (4 * g) = 16 * (g * g) := by
    rw [Int.mul_assoc 4 g (4 * g), ← Int.mul_assoc g 4 g, Int.mul_comm g 4,
        Int.mul_assoc 4 g g, ← Int.mul_assoc 4 4 (g * g)]
    rfl
  exact ⟨by omega, by decide, by decide, by decide⟩
