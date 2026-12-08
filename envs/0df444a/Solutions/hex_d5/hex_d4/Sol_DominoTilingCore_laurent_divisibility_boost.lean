-- Prove2me | solution 1 for DominoTilingCore.laurent_divisibility_boost
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:45:29.707455+00:00
-- url     : https://prove2.me/submissions/47afbeb1-d088-4eca-b9e0-11c063f5e338

import Definitions.hex_84.hex_86.Def_DominoTilingCore_9H5B1H
import Theorems.hex_c6.hex_c8.Thm_DominoTilingCore_geomSum_identity
import Theorems.hex_14.hex_9f.Thm_DominoTilingCore_ipow_mul

open DominoTilingCore

theorem solution (x : Int) (a b : Nat) :
    (x - 1) * geomSum x b = ipow x b - 1 ∧
    (ipow x a - 1) * geomSum (ipow x a) b = ipow x (a * b) - 1 := by
  constructor
  · exact geomSum_identity x b
  · rw [ipow_mul]
    exact geomSum_identity (ipow x a) b
