-- Prove2me | solution 1 for CommutatorMagic.falling_telescope_nu2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:35:02.0943+00:00
-- url     : https://prove2.me/submissions/c0ad9ab3-026e-4f83-a259-c9b5f8d074c3

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A
import Theorems.hex_ea.hex_22.Thm_CommutatorMagic_falling_telescope_nu1

open CommutatorMagic

theorem solution (d j : Nat) (h : j ≤ d) :
    fallingProd d j * ((d + 2) * (d + 1)) =
      fallingProd (d + 2) j * ((d + 2 - j) * (d + 1 - j)) := by
  have h1 := falling_telescope_nu1 d j h
  have h2 := falling_telescope_nu1 (d + 1) j (by omega)
  calc fallingProd d j * ((d + 2) * (d + 1))
      = (fallingProd d j * (d + 1)) * (d + 2) := by ac_rfl
    _ = (fallingProd (d + 1) j * (d + 1 - j)) * (d + 2) := by rw [h1]
    _ = (fallingProd (d + 1) j * (d + 2)) * (d + 1 - j) := by ac_rfl
    _ = (fallingProd (d + 2) j * (d + 2 - j)) * (d + 1 - j) := by rw [h2]
    _ = fallingProd (d + 2) j * ((d + 2 - j) * (d + 1 - j)) := by ac_rfl
