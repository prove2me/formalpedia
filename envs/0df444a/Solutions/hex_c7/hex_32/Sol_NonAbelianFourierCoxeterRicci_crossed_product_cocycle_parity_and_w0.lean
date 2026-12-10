-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.crossed_product_cocycle_parity_and_w0
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:55:28.336831+00:00
-- url     : https://prove2.me/submissions/370b4f04-6b35-43cb-a3f5-1c19cdaf9e35

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution (eu ev : Int)
    (hu : eu = 1 ∨ eu = -1) (hv : ev = 1 ∨ ev = -1) :
    ((1 - eu * ev) = (1 - eu) + (1 - ev) - (1 - eu) * (1 - ev)) ∧
    ((1 - (-eu)) = 2 - (1 - eu)) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
