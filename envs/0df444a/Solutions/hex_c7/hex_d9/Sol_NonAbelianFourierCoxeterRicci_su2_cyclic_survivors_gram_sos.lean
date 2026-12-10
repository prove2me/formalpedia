-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.su2_cyclic_survivors_gram_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:59:16.983839+00:00
-- url     : https://prove2.me/submissions/f51e11c7-507b-492b-9ef9-d61e5985e2f4

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991
import Theorems.hex_4d.hex_13.Thm_NonAbelianFourierCoxeterRicci_sq_nonneg

open NonAbelianFourierCoxeterRicci

theorem solution (x y z : Int) :
    ((16 - 4 * 4) * x * x = 0) ∧
    (6 * x * x - 12 * x * y + 6 * y * y = 6 * ((x - y) * (x - y)) ∧ 0 ≤ 6 * ((x - y) * (x - y))) ∧
    ((4 - 4) * x * x + (4 - 4) * y * y + (16 - 8) * z * z + 2 * (4 - 4) * x * z + 2 * (4 - 4) * y * z = 8 * (z * z) ∧
      0 ≤ 8 * (z * z)) := by
  refine ⟨by grind, ⟨by grind, by have h := sq_nonneg (x - y); omega⟩,
    ⟨by grind, by have h := sq_nonneg z; omega⟩⟩
