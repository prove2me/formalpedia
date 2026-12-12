-- Prove2me | solution 2 for YM247.z4_site_rp_24_orbits_and_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:24:38.542284+00:00
-- url     : https://prove2.me/submissions/d0c96aa8-2451-4424-b65d-81e8fbe0d3ec

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution (m j p0 : Nat) :
    let L := 4 * m
    let halfL := 2 * m
    24 * (L * L * halfL * halfL) = 6 * (L * L * L * L) ∧
    (p0 + 2 * j + 1 + halfL) % 2 = (p0 + 1) % 2 := by
  dsimp only
  refine ⟨?_, by omega⟩
  have h1 : 4 * m = 2 * (2 * m) := by omega
  have hL : (4 * m) * (4 * m) = 4 * ((2 * m) * (2 * m)) := by
    rw [h1]
    rw [Nat.mul_assoc 2 (2 * m) (2 * (2 * m)), ← Nat.mul_assoc (2 * m) 2 (2 * m),
        Nat.mul_comm (2 * m) 2, Nat.mul_assoc 2 (2 * m) (2 * m), ← Nat.mul_assoc 2 2]
  have hA : (4 * m) * (4 * m) * (2 * m) * (2 * m) = ((4 * m) * (4 * m)) * ((2 * m) * (2 * m)) := by
    rw [Nat.mul_assoc ((4 * m) * (4 * m)) (2 * m) (2 * m)]
  have hB : (4 * m) * (4 * m) * (4 * m) * (4 * m) = ((4 * m) * (4 * m)) * ((4 * m) * (4 * m)) := by
    rw [Nat.mul_assoc ((4 * m) * (4 * m)) (4 * m) (4 * m)]
  rw [hA, hB, hL]
  rw [← Nat.mul_assoc 24 (4 * ((2 * m) * (2 * m))) ((2 * m) * (2 * m)),
      ← Nat.mul_assoc 6 (4 * ((2 * m) * (2 * m))) (4 * ((2 * m) * (2 * m)))]
  have hC : 6 * (4 * ((2 * m) * (2 * m))) * (4 * ((2 * m) * (2 * m)))
      = 96 * (((2 * m) * (2 * m)) * ((2 * m) * (2 * m))) := by
    rw [← Nat.mul_assoc 6 4 ((2 * m) * (2 * m)),
        Nat.mul_assoc (6 * 4) ((2 * m) * (2 * m)) (4 * ((2 * m) * (2 * m))),
        ← Nat.mul_assoc ((2 * m) * (2 * m)) 4 ((2 * m) * (2 * m)),
        Nat.mul_comm ((2 * m) * (2 * m)) 4,
        Nat.mul_assoc 4 ((2 * m) * (2 * m)) ((2 * m) * (2 * m)),
        ← Nat.mul_assoc (6 * 4) 4]
  have hD : 24 * (4 * ((2 * m) * (2 * m))) * ((2 * m) * (2 * m))
      = 96 * (((2 * m) * (2 * m)) * ((2 * m) * (2 * m))) := by
    rw [← Nat.mul_assoc 24 4 ((2 * m) * (2 * m)),
        Nat.mul_assoc (24 * 4) ((2 * m) * (2 * m)) ((2 * m) * (2 * m))]
  rw [hC, hD]
